module

public import Purelib.Data.Rat.Interval.Width
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Signed sums of a retained finite family of rational intervals -/

namespace Purelib.Data.Rat.Interval.Arithmetic

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)

/-- Sum both endpoints on the same original finite index carrier. -/
public def finSum {count : Nat} (ranges : Fin count → Bounds) : Bounds :=
  ⟨sumFin (fun index => (ranges index).lower), sumFin (fun index => (ranges index).upper),
    sumFin_le (fun index => (ranges index).valid)⟩

/-- The original finite signed sum lies in the interval obtained from the same indexed ranges. -/
public theorem finSum_contains {count : Nat} (ranges : Fin count → Bounds) (values : Fin count → Rational)
    (inside : ∀ index, (ranges index).Contains (values index)) : (finSum ranges).Contains (sumFin values) :=
  ⟨sumFin_le (fun index => (inside index).1), sumFin_le (fun index => (inside index).2)⟩

/-- The width of the signed sum is exactly the sum of the original interval widths. -/
public theorem finSum_width {count : Nat} (ranges : Fin count → Bounds) :
    (finSum ranges).width = sumFin (fun index => (ranges index).width) :=
  (sumFin_sub (fun index => (ranges index).upper) (fun index => (ranges index).lower)).symm

end Purelib.Data.Rat.Interval.Arithmetic
