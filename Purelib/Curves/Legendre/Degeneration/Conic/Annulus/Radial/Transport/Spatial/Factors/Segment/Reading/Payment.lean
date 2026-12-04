module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values.Sampling.Payment

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading.Movement
public import Purelib.Approximation.Rational.Geometric.Search

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Computed residual and physical-width payments for the actual product

The original seed radius, cofactor square and quadratic sensitivity determine
positive residual and spatial requests. The actual product movement splits
into their three separately paid terms. A finite geometric depth pays the
original segment's physical displacement, including zero-length segments,
without asserting that an existing covered request already meets that depth.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading.Payment

open Purelib.Data.Rat.Fraction.Order

open Purelib
open Purelib.Approximation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.RootContinuation

variable {site : Fin 2} {parameter : Canonical} {quarter : UnitCircuitQuarter}
variable {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 quarter positive}
variable {reference : Fraction.Rational} {referenceInside : FixedRootBoxPath.Inside reference}
variable {source : Transport.Reading actual reference referenceInside}

/-- The identical retained original source radius square. -/
@[expose] def radiusSq (anchor : Parameter.Anchor source.lift) := anchor.seed.separation.radius ^ 2

/-- The actual source radius square is strictly positive. -/
theorem radiusSq_positive (anchor : Parameter.Anchor source.lift) : 0 < radiusSq anchor :=
  Arithmetic.pow_pos_direct anchor.seed.separation.positive 2

/-- The same original signed-square full-product norm floor. -/
@[expose] def floor (anchor : Parameter.Anchor source.lift) :=
  Values.Payment.floor (radiusSq anchor)

/-- The internally derived full-product norm floor is positive. -/
theorem floor_positive (anchor : Parameter.Anchor source.lift) : 0 < floor anchor :=
  Values.Payment.floor_positive (radiusSq_positive anchor)

/-- The unchanged original cofactor square's endpoint-based magnitude ceiling. -/
@[expose] def unitCeiling (site : Fin 2) :=
  Values.Payment.unitCeiling site

/-- The original signed cofactor box gives the same positive ceiling at both labelled collisions. -/
theorem unitCeiling_eq (site : Fin 2) : unitCeiling site = (9 / 2 : Fraction.Rational) :=
  Values.Payment.unitCeiling_eq site

/-- The unchanged original cofactor magnitude ceiling is strictly positive. -/
theorem unitCeiling_positive (site : Fin 2) : 0 < unitCeiling site :=
  Values.Payment.unitCeiling_positive site

/-- The actual normalized spatial sensitivity retained from the original half-gap. -/
@[expose] def sensitivity (site : Fin 2) (parameter : Canonical) :=
  Values.Payment.sensitivity site parameter

/-- The original normalized sensitivity is nonnegative. -/
theorem sensitivity_nonnegative (site : Fin 2) (parameter : Canonical) : 0 ≤ sensitivity site parameter :=
  Values.Payment.sensitivity_nonnegative site parameter

/-- The normalized residual coefficient of the actual full-product movement. -/
@[expose] def normalCoefficient (anchor : Parameter.Anchor source.lift) :=
  Values.Payment.normalCoefficient site (radiusSq anchor)

/-- The normalized residual coefficient is positive on the original signed source window. -/
theorem normalCoefficient_positive (anchor : Parameter.Anchor source.lift) : 0 < normalCoefficient anchor :=
  Values.Payment.normalCoefficient_positive site (radiusSq_positive anchor)

/-- The cofactor residual coefficient of the same full-product movement. -/
@[expose] def unitCoefficient (anchor : Parameter.Anchor source.lift) :=
  Values.Payment.unitCoefficient (radiusSq anchor)

/-- The original cofactor residual coefficient is strictly positive. -/
theorem unitCoefficient_positive (anchor : Parameter.Anchor source.lift) : 0 < unitCoefficient anchor :=
  Values.Payment.unitCoefficient_positive (radiusSq_positive anchor)

/-- The physical displacement coefficient retains both original factor sensitivities. -/
@[expose] def spatialCoefficient (anchor : Parameter.Anchor source.lift) :=
  unitCeiling site * sensitivity site parameter / radiusSq anchor + 80 * radiusSq anchor

/-- The physical displacement coefficient is positive without dividing by a spatial edge length. -/
theorem spatialCoefficient_positive (anchor : Parameter.Anchor source.lift) : 0 < spatialCoefficient anchor :=
  Values.Payment.spatialCoefficient_positive site parameter (radiusSq_positive anchor)

/-- One positive original normalized residual request paying half of its two-observation allowance. -/
@[expose] def normalResidual (anchor : Parameter.Anchor source.lift) : AccuracyRequest :=
  Values.Payment.normalResidual site (radiusSq anchor) (radiusSq_positive anchor)

/-- One positive original cofactor residual request paying half of its independent two-observation allowance. -/
@[expose] def unitResidual (anchor : Parameter.Anchor source.lift) : AccuracyRequest :=
  Values.Payment.unitResidual (radiusSq anchor) (radiusSq_positive anchor)

/-- The computed physical-displacement request pays one eighth of the same original full-product floor. -/
@[expose] def spatialRequest (anchor : Parameter.Anchor source.lift) : AccuracyRequest :=
  Values.Payment.spatialRequest site parameter (radiusSq anchor) (radiusSq_positive anchor)

/-- The actual spatial request retains its original computed floor and physical-displacement coefficient. -/
theorem spatialRequest_tolerance (anchor : Parameter.Anchor source.lift) :
    (spatialRequest anchor).tolerance = floor anchor / (8 * spatialCoefficient anchor) := by
  rfl

variable {anchor : Parameter.Anchor source.lift} {budgets : Budgets anchor} {start finish : Canonical}
variable {segment : ClearSegment (Paths.polynomial parameter) (sourceBox anchor) start finish}
variable {time lastTime : Fraction.Rational}
variable {firstUnit firstNormal lastUnit lastNormal : AccuracyRequest}

/-- The exact original product movement splits into its two residual terms and actual spatial-displacement term. -/
theorem movement_eq :
    productMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
      (firstUnit := firstUnit) (firstNormal := firstNormal) (lastUnit := lastUnit) (lastNormal := lastNormal) =
    normalCoefficient anchor * (firstNormal.tolerance + lastNormal.tolerance) +
      unitCoefficient anchor * (firstUnit.tolerance + lastUnit.tolerance) +
        spatialCoefficient anchor * Norm.Basic.normSq (segment.pointAt time - segment.pointAt lastTime) :=
  Values.Payment.movement_eq

/-- Paid actual residuals and the computed physical displacement give one quarter of the original product floor. -/
theorem movement_le
    (firstUnitPaid : firstUnit.tolerance ≤ (unitResidual anchor).tolerance)
    (lastUnitPaid : lastUnit.tolerance ≤ (unitResidual anchor).tolerance)
    (firstNormalPaid : firstNormal.tolerance ≤ (normalResidual anchor).tolerance)
    (lastNormalPaid : lastNormal.tolerance ≤ (normalResidual anchor).tolerance)
    (spatialPaid : Norm.Basic.normSq (segment.pointAt time - segment.pointAt lastTime) ≤
      (spatialRequest anchor).tolerance) :
    productMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
      (firstUnit := firstUnit) (firstNormal := firstNormal) (lastUnit := lastUnit) (lastNormal := lastNormal) ≤
        floor anchor / 4 :=
  Values.Payment.movement_le (radiusSq_positive anchor)
    firstUnitPaid lastUnitPaid firstNormalPaid lastNormalPaid spatialPaid

/-- One positive physical-parameter width request for the original segment, valid also when its length is zero. -/
@[expose] def widthRequest (anchor : Parameter.Anchor source.lift)
    (_segment : ClearSegment (Paths.polynomial parameter) (sourceBox anchor) start finish) : AccuracyRequest :=
  Values.Payment.widthRequest site parameter (radiusSq anchor) (Norm.Basic.normSq (finish - start))
    (radiusSq_positive anchor) (Norm.Basic.normSq_nonneg _)

/-- An actual original segment parameter-width payment implies the computed physical spatial-displacement payment. -/
theorem spatial_paid_of_width
    (width : (time - lastTime) ^ 2 ≤ (widthRequest anchor segment).tolerance) :
    Norm.Basic.normSq (segment.pointAt time - segment.pointAt lastTime) ≤ (spatialRequest anchor).tolerance := by
  rw [segment.normSq_pointAt_sub_pointAt,
    Fraction.Field.mul_comm ((time - lastTime) ^ 2) (Norm.Basic.normSq (finish - start))]
  exact Values.Payment.spatial_paid_of_width (radiusSq_positive anchor) (Norm.Basic.normSq_nonneg _)
    (Norm.Basic.normSq_nonneg _) (Fraction.Order.Basic.le_refl _) width

/-- The original finite quarter-radius search computes a depth paying the same physical segment width request. -/
def widthMinimum (anchor : Parameter.Anchor source.lift)
    (segment : ClearSegment (Paths.polynomial parameter) (sourceBox anchor) start finish) : Nat :=
  Approximation.Rational.Geometric.Search.firstQuarterBelow 1 0 (widthRequest anchor segment).tolerance

/-- A displayed edge fitting that exact computed depth pays the original physical displacement request. -/
theorem spatial_paid_of_depth
    (width : (time - lastTime) ^ 2 ≤
      quarterRadius 1 (widthMinimum anchor segment)) :
    Norm.Basic.normSq (segment.pointAt time - segment.pointAt lastTime) ≤ (spatialRequest anchor).tolerance :=
  spatial_paid_of_width (width.trans
    (Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate 1 (by decide +kernel) 0
      (widthRequest anchor segment).tolerance (widthRequest anchor segment).positive).le)

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading.Payment
