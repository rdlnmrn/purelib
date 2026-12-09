module

public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Interval.Increment

/-! Squared Gaussian increment estimates obtained by rational subdivision. -/

namespace Purelib.Approximation.Gaussian.Segment.Increment

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Finite midpoint subdivision removes a quartic remainder from a Gaussian increment bound. -/
public theorem remove_quartic (value : Fraction.Rational → Purelib.Data.Gaussian.Basic.Canonical)
    (interval : Interval.Bounds) (quadratic quartic : Fraction.Rational)
    (localBound : ∀ {x y}, interval.Contains x → interval.Contains y →
      normSq (value x - value y) ≤ quadratic * (x - y) ^ 2 + quartic * (x - y) ^ 4)
    {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    normSq (value x - value y) ≤ quadratic * (x - y) ^ 2 :=
  Interval.Increment.remove_quartic_of_split (fun x y => normSq (value x - value y))
    interval (fun {x y} _ _ =>
      Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_le_via (value x) (value ((x + y) / 2)) (value y))
    quadratic quartic localBound xInside yInside

end Purelib.Approximation.Gaussian.Segment.Increment
