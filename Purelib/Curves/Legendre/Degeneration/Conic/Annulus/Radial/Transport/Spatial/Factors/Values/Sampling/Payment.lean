module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values.Sampling
public import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot.Sampling.Product.Request
import Purelib.Data.Fin.Two
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Shared requests for the original paired signed factor observations -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values.Payment

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot.Sampling
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

/-- The same original signed-square full-product norm floor. -/
@[expose] def floor (radiusSq : Fraction.Rational) := radiusSq / 4

/-- The internally derived full-product norm floor is positive. -/
theorem floor_positive {radiusSq : Fraction.Rational} (positive : 0 < radiusSq) : 0 < floor radiusSq :=
  Fraction.Order.Field.div_pos_direct (positive) (by decide +kernel)

/-- The unchanged original cofactor square's endpoint-based magnitude ceiling. -/
@[expose] def unitCeiling (site : Fin 2) := (UnitRoot.box site).normSqBound

/-- The original signed cofactor box gives the same positive ceiling at both labelled collisions. -/
theorem unitCeiling_eq (site : Fin 2) : unitCeiling site = (9 / 2 : Fraction.Rational) := by
  rcases Data.Fin.Two.finTwo_cases site with zero | one
  · subst site
    decide +kernel
  · subst site
    decide +kernel

/-- The unchanged original cofactor magnitude ceiling is strictly positive. -/
theorem unitCeiling_positive (site : Fin 2) : 0 < unitCeiling site := by
  rewrite [unitCeiling_eq]
  decide +kernel

/-- The actual normalized spatial sensitivity retained from the original half-gap. -/
@[expose] def sensitivity (site : Fin 2) (parameter : Canonical) :=
  (Fraction.Cast.fromInt 801 / 64) * Norm.Basic.normSq (halfGap site parameter)

/-- The original normalized sensitivity is nonnegative. -/
theorem sensitivity_nonnegative (site : Fin 2) (parameter : Canonical) : 0 ≤ sensitivity site parameter :=
  Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _)

/-- The normalized residual coefficient of the actual full-product movement. -/
@[expose] def normalCoefficient (site : Fin 2) (radiusSq : Fraction.Rational) :=
  2 * unitCeiling site / radiusSq

/-- The normalized residual coefficient is positive on the original signed source window. -/
theorem normalCoefficient_positive (site : Fin 2) {radiusSq : Fraction.Rational} (positive : 0 < radiusSq) :
    0 < normalCoefficient site radiusSq :=
  Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (by decide +kernel) (unitCeiling_positive site))
    (positive)

/-- The cofactor residual coefficient of the same full-product movement. -/
@[expose] def unitCoefficient (radiusSq : Fraction.Rational) := 160 * radiusSq

/-- The original cofactor residual coefficient is strictly positive. -/
theorem unitCoefficient_positive {radiusSq : Fraction.Rational} (positive : 0 < radiusSq) :
    0 < unitCoefficient radiusSq :=
  Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 160) (by decide +kernel)) (positive)

/-- The physical displacement coefficient retains both original factor sensitivities. -/
@[expose] def spatialCoefficient (site : Fin 2) (parameter : Canonical) (radiusSq : Fraction.Rational) :=
  unitCeiling site * sensitivity site parameter / radiusSq + 80 * radiusSq

/-- The physical displacement coefficient is positive without dividing by a spatial edge length. -/
theorem spatialCoefficient_positive (site : Fin 2) (parameter : Canonical)
    {radiusSq : Fraction.Rational} (positive : 0 < radiusSq) : 0 < spatialCoefficient site parameter radiusSq :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Fraction.Order.Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (unitCeiling_positive site).le (sensitivity_nonnegative site parameter))
      (positive).le)
    (Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide +kernel)) (positive))

/-- One positive original normalized residual request paying half of its two-observation allowance. -/
@[expose] def normalResidual (site : Fin 2) (radiusSq : Fraction.Rational)
    (positive : 0 < radiusSq) : AccuracyRequest :=
  ⟨floor radiusSq / (32 * normalCoefficient site radiusSq),
    Fraction.Order.Field.div_pos_direct (floor_positive positive)
    (Arithmetic.mul_pos_direct (by decide +kernel) (normalCoefficient_positive site positive))⟩

/-- One positive original cofactor residual request paying half of its independent two-observation allowance. -/
@[expose] def unitResidual (radiusSq : Fraction.Rational) (positive : 0 < radiusSq) : AccuracyRequest :=
  ⟨floor radiusSq / (32 * unitCoefficient radiusSq), Fraction.Order.Field.div_pos_direct (floor_positive positive)
    (Arithmetic.mul_pos_direct (by decide +kernel) (unitCoefficient_positive positive))⟩

/-- The computed physical-displacement request pays one eighth of the same original full-product floor. -/
@[expose] def spatialRequest (site : Fin 2) (parameter : Canonical)
    (radiusSq : Fraction.Rational) (positive : 0 < radiusSq) : AccuracyRequest :=
  ⟨floor radiusSq / (8 * spatialCoefficient site parameter radiusSq),
    Fraction.Order.Field.div_pos_direct (floor_positive positive)
    (Arithmetic.mul_pos_direct (by decide +kernel) (spatialCoefficient_positive site parameter positive))⟩

/-- A positive coefficient pays an original scalar request by exact common-factor quotient cancellation. -/
private theorem coefficient_payment (coefficient target scale : Fraction.Rational) (positive : 0 < coefficient) :
    coefficient * (target / (scale * coefficient)) = target / scale := by
  rewrite [Fraction.Field.mul_comm coefficient, Fraction.Field.quotient_mul_reorder]
  rewrite [Fraction.Field.mul_comm target coefficient, Fraction.Field.mul_comm scale coefficient]
  exact Fraction.Field.mul_div_mul_left_direct coefficient target scale positive.ne'

/-- Two residual requests at one thirty-second of the coefficient-scaled floor pay one sixteenth of that floor. -/
private theorem residual_payment (coefficient target : Fraction.Rational) (positive : 0 < coefficient) :
    coefficient * (target / (32 * coefficient) + target / (32 * coefficient)) = target / 16 := by
  calc
    _ = 2 * (coefficient * (target / (32 * coefficient))) := by ring1
    _ = 2 * (target / 32) := congrArg (fun value => 2 * value) (coefficient_payment coefficient target 32 positive)
    _ = _ := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = target * (2 * (32 : Fraction.Rational)⁻¹) := by ring1
        _ = _ := by
          rewrite [show (2 * (32 : Fraction.Rational)⁻¹) = (16 : Fraction.Rational)⁻¹ by decide +kernel]
          rfl

variable {site : Fin 2} {parameter first last : Canonical} {radiusSq : Rational}
variable {firstUnit firstNormal lastUnit lastNormal : AccuracyRequest}

/-- The exact original product movement splits into its two residual terms and actual spatial-displacement term. -/
theorem movement_eq :
    productMovement site parameter radiusSq first last firstUnit firstNormal lastUnit lastNormal =
    normalCoefficient site radiusSq * (firstNormal.tolerance + lastNormal.tolerance) +
      unitCoefficient radiusSq * (firstUnit.tolerance + lastUnit.tolerance) +
        spatialCoefficient site parameter radiusSq * Norm.Basic.normSq (first - last) := by
  unfold productMovement normalMovement unitMovement normalCoefficient unitCoefficient spatialCoefficient
    sensitivity unitCeiling
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct, -eq_self, -iff_self]
  calc
    _ = ((4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹) *
        ((2 * (UnitRoot.box site).normSqBound * (radiusSq)⁻¹) *
            (firstNormal.tolerance + lastNormal.tolerance) +
          ((UnitRoot.box site).normSqBound *
            ((Fraction.Cast.fromInt 801 * (64 : Fraction.Rational)⁻¹) *
              Norm.Basic.normSq (halfGap site parameter)) *
              (radiusSq)⁻¹) *
            Norm.Basic.normSq (first - last)) +
        160 * radiusSq * (firstUnit.tolerance + lastUnit.tolerance) +
        80 * radiusSq *
          Norm.Basic.normSq (first - last) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.mul_inv_cancel _ (by decide +kernel)]
      ring1

/-- Paid actual residuals and the computed physical displacement give one quarter of the original product floor. -/
theorem movement_le (positive : 0 < radiusSq)
    (firstUnitPaid : firstUnit.tolerance ≤ (unitResidual radiusSq positive).tolerance)
    (lastUnitPaid : lastUnit.tolerance ≤ (unitResidual radiusSq positive).tolerance)
    (firstNormalPaid : firstNormal.tolerance ≤ (normalResidual site radiusSq positive).tolerance)
    (lastNormalPaid : lastNormal.tolerance ≤ (normalResidual site radiusSq positive).tolerance)
    (spatialPaid : Norm.Basic.normSq (first - last) ≤
      (spatialRequest site parameter radiusSq positive).tolerance) :
    productMovement site parameter radiusSq first last firstUnit firstNormal lastUnit lastNormal ≤
        floor radiusSq / 4 := by
  rewrite [movement_eq]
  have normal := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstNormalPaid lastNormalPaid)
    (normalCoefficient_positive site positive).le
  have unit := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstUnitPaid lastUnitPaid) (unitCoefficient_positive positive).le
  have spatial := Arithmetic.mul_le_mul_of_nonneg_left_direct spatialPaid
    (spatialCoefficient_positive site parameter positive).le
  have normalBound := normal.trans_eq (residual_payment (normalCoefficient site radiusSq) (floor radiusSq)
    (normalCoefficient_positive site positive))
  have unitBound := unit.trans_eq (residual_payment (unitCoefficient radiusSq) (floor radiusSq)
    (unitCoefficient_positive positive))
  have spatialBound := spatial.trans_eq (coefficient_payment (spatialCoefficient site parameter radiusSq)
    (floor radiusSq) 8
    (spatialCoefficient_positive site parameter positive))
  exact (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct normalBound unitBound) spatialBound).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
      calc
        _ = floor radiusSq * ((16 : Fraction.Rational)⁻¹ + (16 : Fraction.Rational)⁻¹ + (8 : Fraction.Rational)⁻¹) :=
          by ring1
        _ = _ := by
          rewrite [show ((16 : Fraction.Rational)⁻¹ + (16 : Fraction.Rational)⁻¹ + (8 : Fraction.Rational)⁻¹) =
            (4 : Fraction.Rational)⁻¹ by decide +kernel]
          rfl)

/-- The common visible-radius request for both actual product and prepared-root observations. -/
@[expose] def radiusOutput (radiusSq : Rational) (positive : 0 < radiusSq) : AccuracyRequest :=
  ⟨floor radiusSq / Fraction.Cast.fromInt 1024,
    Fraction.Order.Field.div_pos_direct (floor_positive positive) (by decide +kernel)⟩

/-- The common target for the source/prepared observation comparison. -/
@[expose] def comparisonTarget (radiusSq : Rational) (positive : 0 < radiusSq) : AccuracyRequest :=
  ⟨floor radiusSq / Fraction.Cast.fromInt 256,
    Fraction.Order.Field.div_pos_direct (floor_positive positive) (by decide +kernel)⟩

/-- Select one width payment for affine segments below the given squared physical span. -/
@[expose] def widthRequest (site : Fin 2) (parameter : Canonical) (radiusSq span : Rational)
    (positive : 0 < radiusSq) (spanNonnegative : 0 ≤ span) : AccuracyRequest :=
  ⟨(spatialRequest site parameter radiusSq positive).tolerance / (1 + span),
    Fraction.Order.Field.div_pos_direct (spatialRequest site parameter radiusSq positive).positive
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) spanNonnegative)⟩

/-- A paid parameter width and any actual admitted span pay the physical displacement request. -/
theorem spatial_paid_of_width {span actual width : Rational} (positive : 0 < radiusSq)
    (spanNonnegative : 0 ≤ span) (actualNonnegative : 0 ≤ actual)
    (actual_le : actual ≤ span) (width_le : width ≤ (widthRequest site parameter radiusSq span positive
      spanNonnegative).tolerance) : actual * width ≤ (spatialRequest site parameter radiusSq positive).tolerance := by
  let allowance := spatialRequest site parameter radiusSq positive
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct width_le actualNonnegative
  have coefficient : actual / (1 + span) ≤ 1 := by
    apply (Fraction.Order.Field.div_le_iff_pos
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) spanNonnegative)).mpr
    exact actual_le.trans ((show span = 0 + span by ring1).trans_le
      ((Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1)
        (Fraction.Order.Basic.le_refl _)).trans_eq (by ring1)))
  exact scaled.trans (by
    change actual * (allowance.tolerance / (1 + span)) ≤ _
    rw [show actual * (allowance.tolerance / (1 + span)) =
        allowance.tolerance * (actual / (1 + span)) by
      simp only [Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
      ring1]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct coefficient allowance.positive.le).trans_eq
      (Fraction.Field.mul_one_direct _))

/-- The same two visible-radius requests and the paired factor movement pay the exact cached advance sum. -/
theorem advance_payment {radiusSq a b diameter movement : Rational} (positive : 0 < radiusSq)
    (aPaid : a ≤ (radiusOutput radiusSq positive).tolerance)
    (bPaid : b ≤ (radiusOutput radiusSq positive).tolerance)
    (diameterPaid : diameter ≤ floor radiusSq / 16)
    (movementPaid : movement ≤ floor radiusSq / 4) :
    4 * (16 * (a + b) + 4 * (comparisonTarget radiusSq positive).tolerance) +
      4 * diameter + 2 * movement ≤ floor radiusSq := by
  let floor := floor radiusSq
  have visible := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct aPaid bPaid)
    (by decide +kernel : (0 : Rational) ≤ 16)
  have both := Arithmetic.add_le_add_right_direct visible (4 * (comparisonTarget radiusSq positive).tolerance)
  have near := Arithmetic.mul_le_mul_of_nonneg_left_direct both (by decide +kernel : (0 : Rational) ≤ 4)
  have diam := Arithmetic.mul_le_mul_of_nonneg_left_direct diameterPaid (by decide +kernel : (0 : Rational) ≤ 4)
  have move := Arithmetic.mul_le_mul_of_nonneg_left_direct movementPaid (by decide +kernel : (0 : Rational) ≤ 2)
  apply (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct near diam) move).trans
  change 4 * (16 * (floor / Fraction.Cast.fromInt 1024 + floor / Fraction.Cast.fromInt 1024) +
      4 * (floor / Fraction.Cast.fromInt 256)) +
    4 * (floor / 16) + 2 * (floor / 4) ≤ floor
  simp only [Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
  calc
    _ = (4 * (16 * (2 * (Fraction.Cast.fromInt 1024 : Rational)⁻¹) + 4 * (Fraction.Cast.fromInt 256 : Rational)⁻¹) +
        4 * (16 : Rational)⁻¹ + 2 * (4 : Rational)⁻¹) * floor := by ring1
    _ ≤ 1 * floor := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) (floor_positive positive).le
    _ = _ := Fraction.Field.one_mul _

variable {point : Canonical}
variable {unit : Owner ((unitPolynomial site).eval point)}
variable {normal : Owner (Clearance.normalizedRadicand site parameter point)}

/-- The two computed request caches, signed observations and actual product reading. -/
@[expose] def RequestedSamples (values : Values site parameter point unit normal)
    (radiusSq : Rational) (positive : 0 < radiusSq) :=
  Σ requests : {retained : ProductRequests values.unitRoot values.normalRoot
      (unitResidual radiusSq positive) (normalResidual site radiusSq positive) (radiusOutput radiusSq positive) //
      retained = ProductRequests.build values.unitRoot values.normalRoot
        (unitResidual radiusSq positive) (normalResidual site radiusSq positive) (radiusOutput radiusSq positive)},
    Samples values requests.val.first requests.val.last

namespace RequestedSamples

variable {values : Values site parameter point unit normal} {positive : 0 < radiusSq}

/-- Read the stored two factor requests, including the common product-radius input. -/
@[expose] def requests (kept : RequestedSamples values radiusSq positive) := kept.1.val

/-- Read both original observations and their one stored actual product observation. -/
@[expose] def samples (kept : RequestedSamples values radiusSq positive) :
    Samples values kept.requests.first kept.requests.last := kept.2

/-- Compute each exact factor request and observe its retained certificate once. -/
def build (values : Values site parameter point unit normal) (radiusSq : Rational) (positive : 0 < radiusSq) :
    RequestedSamples values radiusSq positive :=
  let requests := ProductRequests.build values.unitRoot values.normalRoot
    (unitResidual radiusSq positive) (normalResidual site radiusSq positive) (radiusOutput radiusSq positive)
  ⟨⟨requests, rfl⟩, Samples.build values requests.first requests.last⟩

/-- The two actual factor observations pay the original product observation radius. -/
theorem product_radius_lt (kept : RequestedSamples values radiusSq positive) :
    kept.samples.product.radius < (radiusOutput radiusSq positive).tolerance := by
  rw [kept.samples.product_eq]
  exact kept.requests.product_radius_lt kept.samples.cofactor kept.samples.ordinate values.value values.value_eq

end RequestedSamples

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values.Payment

end
