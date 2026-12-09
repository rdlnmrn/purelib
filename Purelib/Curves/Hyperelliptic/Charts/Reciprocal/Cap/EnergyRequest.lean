module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Geometric

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Data.Rat

@[expose] public section

/-!
# Finite accuracy selection for the reciprocal cap energy

Both finite depth selections use cached bounds for the retained polynomial.
The aggregate allowance pays every original cap triangle and the full
dyadic face count. The later geometric construction consumes this request.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives (Sample)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differential genus} {index : Nat} {box :
    Geometry.Rational.Box}
  {sample : Sample cap differential index box} {domain :
    Geometry.Rational.Box}

set_option genInjectivity false in
/-- Cached aggregate scale, search index, tolerance and total allowance for `EnergyRequest`. -/
structure EnergyRequestTolerance where
  /-- The cached aggregate factor paying the original triangle count and coefficient ceiling. -/
  scale : Fraction.Rational
  /-- The retained geometric search index for the aggregate tolerance. -/
  toleranceIndex : Nat
  /-- The cached positive local Taylor tolerance. -/
  epsilon : Fraction.Rational
  /-- The cached aggregate allowance for all original cap triangles. -/
  total : Fraction.Rational

set_option genInjectivity false in
/-- Cached spatial depth, diameter and local radius data for `EnergyRequest`. -/
structure EnergyRequestSpatial where
  /-- The cached minimum spatial depth paying the original Taylor remainder. -/
  requiredDepth : Nat
  /-- The retained actual spatial subdivision depth. -/
  depth : Nat
  /-- The cached dyadic squared-diameter bound at the actual depth. -/
  diameter : Fraction.Rational
  /-- The cached tolerance-scaled local radius. -/
  radius : Fraction.Rational

set_option genInjectivity false in
/-- Aggregate tolerance, scale and target-payment laws for `EnergyRequest`. -/
structure EnergyRequestToleranceLaws (bounds : EnergyBounds sample domain) (count : Nat)
    (target : Fraction.Rational) (tolerance : EnergyRequestTolerance) : Prop where
  /-- The original requested aggregate energy error is strictly positive. -/
  target_positive : 0 < target
  /-- The scale is 128 times the original count times twice the coefficient ceiling plus four. -/
  scale_eq : tolerance.scale = 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 4)
  /-- The tolerance index is the original finite quarter-radius search for the scaled target. -/
  toleranceIndex_eq :
    tolerance.toleranceIndex = Search.firstQuarterBelow 1 0 (target / (tolerance.scale + 1))
  /-- The tolerance is the unit geometric quarter-radius at the retained tolerance index. -/
  epsilon_eq : tolerance.epsilon = quarterRadius 1 tolerance.toleranceIndex
  /-- The cached local tolerance is strictly positive. -/
  epsilon_positive : 0 < tolerance.epsilon
  /-- The cached local tolerance is at most one. -/
  epsilon_le_one : tolerance.epsilon ≤ 1
  /-- The aggregate allowance equals the retained count scale times its original tolerance. -/
  total_eq : tolerance.total = tolerance.scale * tolerance.epsilon
  /-- The cached complete allowance is strictly below the original requested target. -/
  accurate : tolerance.total < target

set_option genInjectivity false in
/-- Spatial depth, diameter, radius and Taylor remainder laws for `EnergyRequest`. -/
structure EnergyRequestSpatialLaws (bounds : EnergyBounds sample domain) (minimum : Nat)
    (tolerance : EnergyRequestTolerance) (spatial : EnergyRequestSpatial) : Prop where
  /-- The required depth is the original finite quarter-radius search with the supplied minimum floor. -/
  requiredDepth_eq :
    spatial.requiredDepth = Search.firstQuarterBelow (64 * bounds.remainder) minimum (tolerance.epsilon ^ 2)
  /-- The actual depth is at least the retained accuracy-required depth. -/
  requiredDepth_le : spatial.requiredDepth ≤ spatial.depth
  /-- The actual spatial depth respects the original requested minimum. -/
  minimum_le : minimum ≤ spatial.depth
  /-- The diameter is the scale-64 geometric quarter-radius at the retained depth. -/
  diameter_eq : spatial.diameter = quarterRadius 64 spatial.depth
  /-- The radius is exactly the original tolerance times the retained diameter. -/
  radius_eq : spatial.radius = tolerance.epsilon * spatial.diameter
  /-- The retained diameter pays the original primitive's Taylor remainder ceiling. -/
  taylor : bounds.remainder * spatial.diameter ≤ tolerance.epsilon ^ 2

set_option genInjectivity false in
/-- A finite spatial-depth request paying the original cap Taylor error and complete triangle count.

The cached tolerance and required depth come from the retained polynomial bounds; later depth synchronization preserves
the same target allocation. -/
structure EnergyRequest (bounds : EnergyBounds sample domain) (count : Nat) (target : Fraction.Rational)
    (minimum : Nat) where
  /-- The cached aggregate scale, tolerance index, local tolerance and total allowance. -/
  tolerance : EnergyRequestTolerance
  /-- The cached required depth, actual depth, diameter and local radius. -/
  spatial : EnergyRequestSpatial
  /-- The aggregate tolerance, scale and target-payment laws. -/
  toleranceLaws : EnergyRequestToleranceLaws bounds count target tolerance
  /-- The spatial depth, diameter, radius and Taylor remainder laws. -/
  spatialLaws : EnergyRequestSpatialLaws bounds minimum tolerance spatial

constructive_injectivity EnergyRequest

namespace EnergyRequest

variable {bounds : EnergyBounds sample domain} {count :
  Nat} {target : Fraction.Rational} {minimum : Nat}

/-- The cached aggregate factor paying the original triangle count and coefficient ceiling. -/
abbrev scale (request : EnergyRequest bounds count target minimum) : Fraction.Rational :=
  request.tolerance.scale

/-- The retained geometric search index for the aggregate tolerance. -/
abbrev toleranceIndex (request : EnergyRequest bounds count target minimum) : Nat :=
  request.tolerance.toleranceIndex

/-- The cached positive local Taylor tolerance. -/
abbrev epsilon (request : EnergyRequest bounds count target minimum) : Fraction.Rational :=
  request.tolerance.epsilon

/-- The cached minimum spatial depth paying the original Taylor remainder. -/
abbrev requiredDepth (request : EnergyRequest bounds count target minimum) : Nat :=
  request.spatial.requiredDepth

/-- The retained actual spatial subdivision depth. -/
abbrev depth (request : EnergyRequest bounds count target minimum) : Nat :=
  request.spatial.depth

/-- The cached dyadic squared-diameter bound at the actual depth. -/
abbrev diameter (request : EnergyRequest bounds count target minimum) : Fraction.Rational :=
  request.spatial.diameter

/-- The cached tolerance-scaled local radius. -/
abbrev radius (request : EnergyRequest bounds count target minimum) : Fraction.Rational :=
  request.spatial.radius

/-- The cached aggregate allowance for all original cap triangles. -/
abbrev total (request : EnergyRequest bounds count target minimum) : Fraction.Rational :=
  request.tolerance.total

/-- The original requested aggregate energy error is strictly positive. -/
theorem target_positive (request : EnergyRequest bounds count target minimum) : 0 < target :=
  request.toleranceLaws.target_positive

/-- The scale is 128 times the original count times twice the coefficient ceiling plus four. -/
theorem scale_eq (request : EnergyRequest bounds count target minimum) :
    request.scale = 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 4) :=
  request.toleranceLaws.scale_eq

/-- The tolerance index is the original finite quarter-radius search for the scaled target. -/
theorem toleranceIndex_eq (request : EnergyRequest bounds count target minimum) :
    request.toleranceIndex = Search.firstQuarterBelow 1 0 (target / (request.scale + 1)) :=
  request.toleranceLaws.toleranceIndex_eq

/-- The tolerance is the unit geometric quarter-radius at the retained tolerance index. -/
theorem epsilon_eq (request : EnergyRequest bounds count target minimum) :
    request.epsilon = quarterRadius 1 request.toleranceIndex :=
  request.toleranceLaws.epsilon_eq

/-- The cached local tolerance is strictly positive. -/
theorem epsilon_positive (request : EnergyRequest bounds count target minimum) : 0 < request.epsilon :=
  request.toleranceLaws.epsilon_positive

/-- The cached local tolerance is at most one. -/
theorem epsilon_le_one (request : EnergyRequest bounds count target minimum) : request.epsilon ≤ 1 :=
  request.toleranceLaws.epsilon_le_one

/-- The required depth is the original finite quarter-radius search with the supplied minimum floor. -/
theorem requiredDepth_eq (request : EnergyRequest bounds count target minimum) :
    request.requiredDepth = Search.firstQuarterBelow (64 * bounds.remainder) minimum (request.epsilon ^ 2) :=
  request.spatialLaws.requiredDepth_eq

/-- The actual depth is at least the retained accuracy-required depth. -/
theorem requiredDepth_le (request : EnergyRequest bounds count target minimum) :
    request.requiredDepth ≤ request.depth :=
  request.spatialLaws.requiredDepth_le

/-- The actual spatial depth respects the original requested minimum. -/
theorem minimum_le (request : EnergyRequest bounds count target minimum) : minimum ≤ request.depth :=
  request.spatialLaws.minimum_le

/-- The diameter is the scale-64 geometric quarter-radius at the retained depth. -/
theorem diameter_eq (request : EnergyRequest bounds count target minimum) :
    request.diameter = quarterRadius 64 request.depth :=
  request.spatialLaws.diameter_eq

/-- The radius is exactly the original tolerance times the retained diameter. -/
theorem radius_eq (request : EnergyRequest bounds count target minimum) :
    request.radius = request.epsilon * request.diameter :=
  request.spatialLaws.radius_eq

/-- The retained diameter pays the original primitive's Taylor remainder ceiling. -/
theorem taylor (request : EnergyRequest bounds count target minimum) :
    bounds.remainder * request.diameter ≤ request.epsilon ^ 2 :=
  request.spatialLaws.taylor

/-- The aggregate allowance equals the retained count scale times its original tolerance. -/
theorem total_eq (request : EnergyRequest bounds count target minimum) :
    request.total = request.scale * request.epsilon :=
  request.toleranceLaws.total_eq

/-- The cached complete allowance is strictly below the original requested target. -/
theorem accurate (request : EnergyRequest bounds count target minimum) : request.total < target :=
  request.toleranceLaws.accurate

/-- Select a positive tolerance and spatial depth paying the polynomial remainder and finite triangle count.

The cached scale determines the tolerance search, and the retained remainder
fixes a spatial depth respecting the supplied minimum. Both searches retain
their exact results and certify the aggregate target payment. -/
def build (bounds : EnergyBounds sample domain) (count : Nat) (target : Fraction.Rational) (positive : 0 <
  target) (minimum : Nat) :
    EnergyRequest bounds count target minimum := by
  let scale := 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 4)
  have countNonnegative : (0 : Fraction.Rational) ≤ (count : Fraction.Rational) := Fraction.Cast.Order.natCast_le_direct
    (Nat.zero_le count)
  have constantNonnegative : (0 : Fraction.Rational) ≤ 128 := by decide +kernel
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct constantNonnegative countNonnegative)
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) bounds.coefficient_nonnegative) (by decide))
  have denominatorPositive : 0 < scale + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct scaleNonnegative
    (by decide)
  let toleranceIndex := Search.firstQuarterBelow 1 0 (target / (scale + 1))
  let epsilon := quarterRadius 1 toleranceIndex
  have epsilonPositive : 0 < epsilon := quarterRadius_pos (by decide) toleranceIndex
  have tiny : epsilon < target / (scale + 1) := Search.firstQuarterBelow_accurate 1 (by decide) 0 _
    (Field.div_pos_direct positive denominatorPositive)
  have paid : epsilon * (scale + 1) < target := (Field.lt_div_iff_pos denominatorPositive).mp tiny
  let depth := Search.firstQuarterBelow (64 * bounds.remainder) minimum (epsilon ^ 2)
  let diameter := quarterRadius 64 depth
  refine ⟨⟨scale, toleranceIndex, epsilon, scale * epsilon⟩,
    ⟨depth, depth, diameter, epsilon * diameter⟩,
    ⟨positive, rfl, rfl, rfl, epsilonPositive,
      quarterRadius_le_scale (by decide) toleranceIndex, rfl, ?_⟩,
    ⟨rfl, le_rfl, Search.firstQuarterBelow_ge _ minimum _, rfl, rfl, ?_⟩⟩
  · have enlarged : scale ≤ scale + 1 := by
      calc
        scale = scale + 0 := by ring1
        _ ≤ scale + 1 := Arithmetic.add_le_add_direct (Basic.le_refl scale) (by decide)
    exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct enlarged epsilonPositive.le).trans_eq (by
      ring1)).trans_lt paid
  · have same : bounds.remainder * diameter = quarterRadius (64 * bounds.remainder) depth := by
      simp only [diameter, quarterRadius, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [same]
    exact (Search.firstQuarterBelow_accurate _ (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (by decide : 0 ≤ 64)) bounds.remainder_nonnegative)
      minimum _ (Arithmetic.pow_pos_direct epsilonPositive 2)).le

/-- Synchronize several retained requests without repeating their bound calculation or accuracy search. The smaller
diameter preserves Taylor's estimate and the aggregate allowance, including the larger face count. -/
def atDepth (request : EnergyRequest bounds count target
  minimum) (depth : Nat)
    (later : request.depth ≤ depth) : EnergyRequest bounds
      count target minimum := by
  let diameter := quarterRadius 64 depth
  have smaller : diameter ≤ request.diameter := by
    rw [request.diameter_eq]
    exact quarterRadius_antitone (by decide +kernel) later
  exact ⟨request.tolerance,
    ⟨request.requiredDepth, depth, diameter, request.epsilon * diameter⟩,
    request.toleranceLaws,
    ⟨request.requiredDepth_eq, request.requiredDepth_le.trans later, request.minimum_le.trans later,
      rfl, rfl,
      (Arithmetic.mul_le_mul_of_nonneg_left_direct smaller
        bounds.remainder_nonnegative).trans request.taylor⟩⟩

/-- The retained dyadic squared-diameter bound is strictly positive. -/
theorem diameter_positive (request : EnergyRequest bounds count
  target minimum) : 0 < request.diameter := by
  rw [request.diameter_eq]
  exact quarterRadius_pos (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 64)) request.depth

/-- The retained tolerance-scaled radius is strictly positive. -/
theorem radius_positive (request : EnergyRequest bounds count
  target minimum) : 0 < request.radius := by
  rw [request.radius_eq]
  exact Arithmetic.mul_pos_direct request.epsilon_positive request.diameter_positive

open Purelib.Algebra in
/-- The fine-face count cancels the squared-diameter factor.

At every retained depth, the count is twice four to that depth and the
squared-diameter allowance is the scale-64 quarter radius. Their product
is exactly 128. -/
theorem face_count_cancel (request : EnergyRequest bounds count
  target minimum) :
    ((2 * 4 ^ request.depth : Nat) : Fraction.Rational) * request.diameter = 128 := by
  rw [request.diameter_eq]
  simp only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, quarterRadius]
  calc
    _ = 2 * ((64 / (4 : Fraction.Rational) ^ request.depth) * (4 : Fraction.Rational) ^ request.depth) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.pow_pos_direct (by decide) request.depth).ne']; ring1

end EnergyRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
