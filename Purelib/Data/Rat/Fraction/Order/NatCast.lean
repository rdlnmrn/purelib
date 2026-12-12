module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Order.Basic

public section

/-!
# Exact local certificates for the prepared cyclic quartic

The first outer cell of the canonical connector from `-1` to `1` runs along
the horizontal line `im z = -1/2`, from `-5/4` to `-1`.  This file records
the nine endpoints of its depth-three dyadic subdivision and caches the exact
values of `z^4 - 1` there as reduced constructive rationals.

Storing the reduced representatives, including their explicit Bezout
certificates, is important for the later prepared-sheet checks: direct box
clearance can inspect these small values instead of repeatedly normalizing the
large rational expression obtained by polynomial evaluation.
-/

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- A positive natural number has a positive canonical rational cast. -/
theorem natCast_pos_direct (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- Every natural-number cast to the canonical rational carrier is nonnegative. -/
public theorem qNatNonnegative (n : Nat) : (0 : Fraction.Rational) ≤ n
  :=
  Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)

end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem qNatPositiveLate (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- Weak comparison of natural numerators is preserved by rational division by a common positive natural denominator. -/
public theorem lateNatDivLeNatDiv (m n d : Nat) (lessEqual : m ≤ n)
    (positive : 0 < d) : (m : Fraction.Rational) / d ≤ (n : Fraction.Rational) / d := by
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct lessEqual)
      (Fraction.Order.Field.inv_pos_direct
        (qNatPositiveLate d positive)).le

end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem qNatPositiveRecenter (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem qNatPositiveSecond (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Data.Rat.Fraction.Order.NatCast

namespace Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticPreparedCertificates

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem qNatPositive (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticPreparedCertificates

namespace Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticPreparedSecondCell

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem qNatPositive (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticPreparedSecondCell

namespace Purelib.Data.Rat.Fraction.Order.NatCast

open Purelib.Data.Rat in
/-- A positive natural number has positive canonical rational cast. -/
private theorem firstConnectorCastPositive (n : Nat) (positive : 0 < n) :
    (0 : Fraction.Rational) < n :=
  Fraction.Cast.Order.natCast_pos_direct positive
end Purelib.Data.Rat.Fraction.Order.NatCast

end
