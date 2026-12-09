module

public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Refine the original rim until both parts of its chord budget fit -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_ge firstQuarterBelow_accurate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Select one extra depth paying the original spatial movement and both observation tails.

Half the supplied chord budget pays the radius-normalized source motion.
The other half pays the native source and cyclic join observations.
The retained lower depth allows the same refinement to pay other geometry.
-/
public def prepareRimChordDepth (maximum : Rational) (positive : 0 < maximum) (minimum : Nat) :
    {depth : Nat // minimum ≤ depth ∧
      quarterRadius ((1024 : Rational) ^ 2) depth < (maximum / 2) ^ 2 ∧ quarterRadius 1 depth < maximum / 2} := by
  let half := maximum / 2
  have halfPositive : 0 < half := Field.div_pos_direct positive (by decide)
  let motion := (1024 : Rational) ^ 2
  let spatial := firstQuarterBelow motion minimum (half ^ 2)
  let depth := firstQuarterBelow 1 spatial half
  have spatialFloor : minimum ≤ spatial := firstQuarterBelow_ge _ _ _
  have both : spatial ≤ depth := firstQuarterBelow_ge _ _ _
  have motionNonnegative : 0 ≤ motion := Arithmetic.sq_nonneg_direct _
  have motionSmall : quarterRadius motion spatial < half ^ 2 :=
    firstQuarterBelow_accurate motion motionNonnegative minimum _ (Arithmetic.pow_pos_direct halfPositive 2)
  have tailSmall : quarterRadius 1 depth < half :=
    firstQuarterBelow_accurate 1 (by decide) spatial half halfPositive
  exact ⟨depth, spatialFloor.trans both,
    (quarterRadius_antitone motionNonnegative both).trans_lt motionSmall, tailSmall⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
