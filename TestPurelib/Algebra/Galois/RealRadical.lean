module

import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Algebra.Galois.RealRadical
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field

/-!
# Regressions for ordered real radical towers and Wantzel–Hölder *casus irreducibilis*
-/

namespace TestPurelib.Algebra.Galois.RealRadical

open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)

private theorem test_no_primitive_cube_root {α : Rational} (hα : α ≠ 0) (x : Rational) :
    rationalOrderedField.Pos (x ^ 2 + α * x + α ^ 2) :=
  rationalOrderedField.no_primitive_cube_root hα x

private theorem test_odd_pow_injective {x y : Rational} (h : x ^ 3 = y ^ 3) : x = y :=
  rationalOrderedField.odd_pow_injective 1 h

private theorem test_x3_sub_3x_add_1_no_real_radical {h d : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (T : RealRadicalTower h d F ordF) (β : AlgElem F.toFinAlgebra) :
    evalPolyAlg nonagonCosPoly β ≠ 0 :=
  casus_irreducibilis_x3_sub_3x_add_1 T β

private theorem test_heptagon_cos_no_real_radical {h d : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (T : RealRadicalTower h d F ordF) (β : AlgElem F.toFinAlgebra) :
    evalPolyAlg heptagonCosPoly β ≠ 0 :=
  casus_irreducibilis_heptagon_cos T β

private theorem test_fieldExtNorm_scalar_base (c : Rational) :
    fieldExtNorm (baseFieldExt Rational (one_ne_zero_of_charZero charZero_rational))
      (AlgElem.scalar c) = c ^ 1 :=
  fieldExtNorm_scalar _ c

end TestPurelib.Algebra.Galois.RealRadical
