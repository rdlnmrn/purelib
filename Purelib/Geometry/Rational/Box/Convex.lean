module

public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Strict containment along an affine segment to a closed rational box point. -/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A strict interior point interpolated towards a closed box point stays strictly inside.

The point has the displayed original rational coordinates, including at parameter zero
and when the second point lies on one or more sides of the original box. -/
theorem strictContains_affine {box : Box} {q p : Data.Gaussian.Basic.Canonical}
    (hq : box.StrictContains q) (hp : box.Contains p)
    {s : Fraction.Rational} (lower : 0 ≤ s) (upper : s < 1) :
    box.StrictContains ⟨(1 - s) * q.re + s * p.re, (1 - s) * q.im + s * p.im⟩ := by
  have positive : 0 < 1 - s := Arithmetic.sub_pos_direct upper
  have coordinate (lo hi a b : Fraction.Rational)
      (haLo : lo < a) (haHi : a < hi) (hbLo : lo ≤ b) (hbHi : b ≤ hi) :
      lo < (1 - s) * a + s * b ∧ (1 - s) * a + s * b < hi := by
    have lstrict := Arithmetic.mul_lt_mul_of_pos_left_direct positive haLo
    have lweak := Arithmetic.mul_le_mul_of_nonneg_left_direct hbLo lower
    have ustrict := Arithmetic.mul_lt_mul_of_pos_left_direct positive haHi
    have uweak := Arithmetic.mul_le_mul_of_nonneg_left_direct hbHi lower
    constructor
    · calc
        lo = (1 - s) * lo + s * lo := by ring1
        _ < (1 - s) * a + s * lo := Arithmetic.add_lt_add_right_direct lstrict _
        _ ≤ (1 - s) * a + s * b := Arithmetic.add_le_add_direct (Basic.le_refl _) lweak
    · calc
        (1 - s) * a + s * b ≤ (1 - s) * a + s * hi :=
          Arithmetic.add_le_add_direct (Basic.le_refl _) uweak
        _ < (1 - s) * hi + s * hi := Arithmetic.add_lt_add_right_direct ustrict _
        _ = hi := by ring1
  have x := coordinate box.xLower box.xUpper q.re p.re hq.1 hq.2.1 hp.1 hp.2.1
  have y := coordinate box.yLower box.yUpper q.im p.im hq.2.2.1 hq.2.2.2 hp.2.2.1 hp.2.2.2
  exact ⟨x.1, x.2, y.1, y.2⟩

end Purelib.Geometry.Rational.Box
