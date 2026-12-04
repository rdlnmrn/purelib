module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Reading
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic.Positive
-- The readback reduces the same original directed tagged reading.
-- The signed omitted end reduces the original OmittedArc.read constructor.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.Integration.Partition.Interval.Reading.Enclosure
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Enclosure
import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Tactic.Ring

/-! # Enclosed readings of the original curved height-trim side -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add mul scale add_contains scale_contains mul_contains reciprocal
  reciprocal_contains floorAt floorAt_contains powNonnegative powNonnegative_contains dividePositive
  dividePositive_contains)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
  (Quadrature densityEnclosure densityEnclosure_contains normalizerEnclosure normalizerEnclosure_contains)

/-- Enclose the original horizontal coordinate on the reversed clock. -/
private def coordinate (span : Bounds) : Bounds := floorAt (scale (-1) span) (1 / 2)

/-- Every actual arc tag keeps its original reversed coordinate in the computed range. -/
private theorem coordinate_contains {span : Bounds} {time : Rational}
    (inside : span.Contains time) (active : extent.Contains time) :
    (coordinate span).Contains (-time) := by
  have raw := scale_contains (-1) span inside
  rw [show (-1 : Rational) * time = -time by ring1] at raw
  have lower := Arithmetic.neg_le_neg_direct active.2
  exact floorAt_contains raw
    ((show (1 / 2 : Rational) = -extent.upper by decide +kernel).trans_le lower)

/-- The original entire arc is at least half a horizontal unit from the denominator zero. -/
private theorem coordinate_pos (span : Bounds) : 0 < (coordinate span).lower :=
  (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le (Basic.le_max_left _ _)

/-- Invert a positive range raised to the specified power. -/
private def reciprocalPower (range : Bounds) (positive : 0 < range.lower) (n : Nat) : Bounds :=
  reciprocal (powNonnegative range positive.le n) (Arithmetic.pow_pos_direct positive n)

/-- The inverse power contains the divided unit on each original admitted point. -/
private theorem reciprocalPower_contains {range : Bounds} {value : Rational}
    (positive : 0 < range.lower) (n : Nat) (inside : range.Contains value) :
    (reciprocalPower range positive n).Contains (1 / value ^ n) := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  exact reciprocal_contains _ _ (powNonnegative_contains positive.le n inside)

/-- Retain the positive analytic determinant bound for the actual induced slope. -/
private def determinantRange (x : Bounds) (positive : 0 < x.lower) : Bounds :=
  floorAt (add (add (constant 1) (reciprocalPower x positive 1).square)
    (powNonnegative x positive.le 2).square) 1

/-- The original induced metric's exact determinant is present in the calculated range. -/
private theorem determinantRange_contains {x : Bounds} {value : Rational}
    (positive : 0 < x.lower) (inside : x.Contains value) :
    (determinantRange x positive).Contains (determinant value) ∧ 1 ≤ determinant value := by
  have inv := reciprocalPower_contains positive 1 inside
  rw [pow_one] at inv
  have raw := add_contains _ _
    (add_contains _ _ (show (constant 1).Contains 1 from ⟨le_rfl, le_rfl⟩) (Bounds.square_contains inv))
    (Bounds.square_contains (powNonnegative_contains positive.le 2 inside))
  have lower : 1 ≤ determinant value :=
    (show (1 : Rational) = 1 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _))
  exact ⟨floorAt_contains raw lower, lower⟩

/-- Enclose the exact squared speed of the original height-level parameterization. -/
private def speed (x : Bounds) (positive : 0 < x.lower) : Bounds :=
  floorAt (add (constant 1) (reciprocalPower x positive 3).square) 1

/-- The original squared speed lies in the computed floor-preserving interval. -/
private theorem speed_contains {x : Bounds} {value : Rational} (positive : 0 < x.lower)
    (inside : x.Contains value) : (speed x positive).Contains (1 + (1 / value ^ 3) ^ 2) :=
  floorAt_contains (add_contains _ _ (show (constant 1).Contains 1 from ⟨le_rfl, le_rfl⟩)
    (Bounds.square_contains (reciprocalPower_contains positive 3 inside)))
    ((show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _)))

/-- Enclose the original signed normalized coefficient on one arc clock cell.

The auxiliary period range uses the same weight as the original induced
determinant. The denominator enclosure is shared by every original cell.
-/
private def coefficientRange (periodDepth : Nat) (normalizer : {values : Bounds // 4 ≤ values.lower})
    (span : Bounds) : Bounds :=
  let x := coordinate span
  let positive := coordinate_pos span
  let det := determinantRange x positive
  let v := speed x positive
  let numerator := scale 3 (reciprocalPower x positive 4)
  let onePositive : (0 : Rational) < 1 := by decide +kernel
  let ratio := dividePositive (dividePositive numerator det (onePositive.trans_le (Basic.le_max_left _ _)))
    v (onePositive.trans_le (Basic.le_max_left _ _))
  scale (-1) (dividePositive (mul (densityEnclosure det periodDepth) ratio) normalizer.val
    ((show (0 : Rational) < 4 by decide +kernel).trans_le normalizer.property))

/-- Each covered clock point and later period quadrature reads the enclosed original coefficient. -/
private theorem coefficientRange_contains (periodDepth extra : Nat) {span : Bounds} {time : Rational}
    (inside : span.Contains time) (active : extent.Contains time) :
    (coefficientRange periodDepth (normalizerEnclosure periodDepth) span).Contains
      (coefficient (Quadrature.build (periodDepth + extra)) time) := by
  let x := coordinate span
  let positive := coordinate_pos span
  have xIn := coordinate_contains inside active
  have det := determinantRange_contains positive xIn
  have v := speed_contains positive xIn
  have numerator := scale_contains 3 _ (reciprocalPower_contains positive 4 xIn)
  have scaleDiv (denominator : Rational) : (3 : Rational) * (1 / denominator) = 3 / denominator := by
    rw [Fraction.Field.div_eq_mul_inv_direct 1 denominator, Fraction.Field.one_mul,
      Fraction.Field.div_eq_mul_inv_direct 3 denominator]
  rw [scaleDiv] at numerator
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have detPositive : 0 < (determinantRange x positive).lower :=
    onePositive.trans_le (Basic.le_max_left _ _)
  have vPositive : 0 < (speed x positive).lower :=
    onePositive.trans_le (Basic.le_max_left _ _)
  have ratio := dividePositive_contains vPositive (dividePositive_contains detPositive numerator det.1) v
  have weighted := mul_contains _ _ (densityEnclosure_contains det.1 det.2 periodDepth extra) ratio
  let den := normalizerEnclosure periodDepth
  have denPositive := (show (0 : Rational) < 4 by decide +kernel).trans_le den.property
  have normalized := scale_contains (-1) _ (dividePositive_contains denPositive weighted
    (normalizerEnclosure_contains periodDepth extra))
  unfold coefficient
  have negate (value : Rational) : -value = (-1) * value := by ring1
  rw [negate]
  exact normalized

/-- Sum the original arc coefficient ranges on the retained directed dyadic clock. -/
public def readEnclosure (span : Bounds) (clockDepth periodDepth : Nat) : Bounds :=
  Clock.dyadicEnclosure (coefficientRange periodDepth (normalizerEnclosure periodDepth)) span clockDepth

/-- All later period and side-clock stages of the same original arc lie in this signed interval. -/
public theorem readEnclosure_contains {span : Bounds} (active : span.Refines extent)
    (clockDepth periodDepth clockExtra periodExtra : Nat) :
    (readEnclosure span clockDepth periodDepth).Contains
      (read (Quadrature.build (periodDepth + periodExtra)) span (clockDepth + clockExtra)) :=
  Clock.dyadicEnclosure_contains _ _ span clockDepth clockExtra fun _ refines _ inside =>
    coefficientRange_contains periodDepth periodExtra inside
      ⟨active.1.trans (refines.1.trans inside.1), (inside.2.trans refines.2).trans active.2⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- The retained original side clock stays within the entire level arc. -/
private theorem arcSpan_refines : saved.arcSpan.Refines Arc.extent :=
  ⟨Arithmetic.neg_le_neg_direct (saved.lower.interval.valid.trans saved.refines.1.2), le_rfl⟩

/-- Enclose the smooth curvature of the retained actual level arc separately from its missing end. -/
public def arcReadingEnclosure (clockDepth periodDepth : Nat) : Bounds :=
  Arc.readEnclosure saved.arcSpan clockDepth periodDepth

/-- Enclose every later dyadic reading on the same actual retained span of the level arc. -/
public theorem arcReadingEnclosure_contains (clockDepth periodDepth clockExtra periodExtra : Nat) :
    (saved.arcReadingEnclosure clockDepth periodDepth).Contains
      (saved.readArc (Quadrature.build (periodDepth + periodExtra)) (clockDepth + clockExtra)) :=
  Arc.readEnclosure_contains (saved.arcSpan_refines) clockDepth periodDepth clockExtra periodExtra

/-- Pay the missing end of the original level arc using its same nonrational endpoint bracket. -/
public def arcEndpointEnclosure : Bounds :=
  let budget := (144 : Rational) * saved.lower.interval.width
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 144)
    saved.lower.interval.width_nonneg
  ⟨-budget, 0, (Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)⟩

/-- Every genuine omitted end-span of the same arc uses the separately retained bracket allowance.

The coefficient is nonpositive everywhere on this clock. The original
forward widths therefore cannot produce a positive missing term.
-/
public theorem arcEndpointEnclosure_contains (grid : Quadrature) (span : Bounds)
    (inside : span.Refines saved.arcEndpoint) (clockDepth : Nat) :
    saved.arcEndpointEnclosure.Contains (saved.omittedArc grid span inside clockDepth).total := by
  let result := saved.omittedArc grid span inside clockDepth
  have paid := saved.omittedArc_paid grid span inside clockDepth
  have reverse : -result.total ≤ 144 * saved.lower.interval.width :=
    (Basic.le_max_right result.total (-result.total)).trans paid
  have signed := (Clock.dyadic_chain span clockDepth).taggedReading_bounds
    (Clock.dyadic_ordered span clockDepth) (Arc.coefficient grid) (fun cell belongs => by
      have atTag := (Clock.dyadic_contained span clockDepth belongs).1
      exact Arc.coefficient_bounds grid
        ⟨saved.arcEndpoint_refines.1.trans (inside.1.trans atTag.1),
          (atTag.2.trans inside.2).trans saved.arcEndpoint_refines.2⟩)
  refine ⟨(Arithmetic.neg_le_neg_direct reverse).trans_eq (neg_neg _), ?_⟩
  change result.total ≤ 0
  have readback : result.total = Clock.taggedReading (Clock.dyadic span clockDepth) (Arc.coefficient grid) := by
    unfold result omittedArc OmittedArc.read
    rfl
  rw [readback]
  exact signed.2.trans_eq (mul_zero _)

/-- The new signed end-span between two nested readings of the same original bottom meet. -/
@[expose] public def arcExtension {later : Nat} (next : Slab unit later) (ordered : depth ≤ later) : Bounds :=
  ⟨-next.lower.interval.lower, -saved.lower.interval.lower,
    Arithmetic.neg_le_neg_direct (saved.bottomBracket_refines next ordered).1⟩

/-- Every point of the new end-span lies in the original shared bottom bracket. -/
public theorem arcExtension_refines {later : Nat} (next : Slab unit later) (ordered : depth ≤ later) :
    (saved.arcExtension next ordered).Refines saved.arcEndpoint :=
  ⟨Arithmetic.neg_le_neg_direct (next.lower.interval.valid.trans
    (saved.bottomBracket_refines next ordered).2), le_rfl⟩

/-- Read the entire later retained arc on the concatenated original clocks.

The added span has the next bracket's inside marker for its source and
the earlier marker for its target. The second clock retains the same
original side cells after that shared marker.
-/
@[expose] public def extendedArcReading {later : Nat} (next : Slab unit later) (ordered : depth ≤ later)
    (grid : Quadrature) (clockDepth endpointDepth : Nat) : Rational :=
  (saved.omittedArc grid (saved.arcExtension next ordered) (saved.arcExtension_refines next ordered)
    endpointDepth).total + saved.readArc grid clockDepth

/-- Enclose the entire later retained arc, keeping the original bracket allowance and smooth rule independent. -/
public theorem extendedArcReading_enclosed {later : Nat} (next : Slab unit later) (ordered : depth ≤ later)
    (clockDepth periodDepth clockExtra periodExtra endpointDepth : Nat) :
    (add saved.arcEndpointEnclosure (saved.arcReadingEnclosure clockDepth periodDepth)).Contains
      (saved.extendedArcReading next ordered (Quadrature.build (periodDepth + periodExtra))
        (clockDepth + clockExtra) endpointDepth) :=
  add_contains _ _
    (saved.arcEndpointEnclosure_contains _ _ (saved.arcExtension_refines next ordered) _)
    (saved.arcReadingEnclosure_contains _ _ _ _)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
