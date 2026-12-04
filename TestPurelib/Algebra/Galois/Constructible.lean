module

import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Data.Rat.Fraction

/-!
# Regressions for Straightedge-and-Compass Constructibility (Gauss–Wantzel)

Exercises Wantzel's degree theorem, the four classical impossibility theorems
(doubling the cube, trisecting `60°`, regular `7`-gon and `9`-gon), positive
Gauss–Wantzel constructibility for Fermat primes (`p = 5` and `p = 17`),
maximal real cyclotomic subfields, and the explicit height-`1` pentagon and
height-`3` regular `17`-gon towers.
-/

namespace TestPurelib.Algebra.Galois.Constructible

open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)

/-- Regression 1: Doubling the cube (`X^3 - 2`) has no root in any quadratic field tower over `ℚ`. -/
private theorem test_doubling_cube {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) : evalPolyAlg doublingCubePoly α ≠ 0 :=
  doubling_cube_impossible T α

/-- Regression 2: Trisecting `60°` (`8X^3 - 6X - 1`) has no root in any quadratic field tower over `ℚ`. -/
private theorem test_trisect_60 {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) : evalPolyAlg trisect60Poly α ≠ 0 :=
  trisecting_sixty_deg_impossible T α

/-- Regression 3: Regular `7`-gon (`2 cos(2π/7)` and `Φ_7(X)`) is not constructible. -/
private theorem test_heptagon {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg heptagonCosPoly α ≠ 0 ∧ evalPolyAlg (polySumOnes 7) α ≠ 0 :=
  ⟨heptagon_nonconstructible T α, heptagon_cyclotomic_nonconstructible T α⟩

/-- Regression 4: Regular `9`-gon (`2 cos(2π/9)`) is not constructible. -/
private theorem test_nonagon {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) : evalPolyAlg nonagonCosPoly α ≠ 0 :=
  nonagon_nonconstructible T α

/-- Regression 5: Positive Gauss–Wantzel for Fermat primes `p = 5` (`5 - 1 = 2^2`) and `p = 17` (`17 - 1 = 2^4`). -/
private def test_fermat_5 :=
  fermat_prime_constructible 5 prime_five (k := 2) rfl

private def test_fermat_17 :=
  fermat_prime_constructible 17 prime_seventeen (k := 4) rfl

private theorem test_fermat_17_isQuadratic : test_fermat_17.2.2.2.1.val.IsQuadratic :=
  test_fermat_17.2.2.2.1.property

/-- Regression 6: Maximal real subfield `ℚ(ζ_17)^+` embeds into a purely quadratic tower over `ℚ`. -/
private def test_fermat_17_real :=
  fermat_prime_real_cos_constructible 17 prime_seventeen (k := 3) rfl

/-- Regression 7: Explicit height-`1` regular pentagon (`X^2 + X - 1 = 0`). -/
private theorem test_regular_pentagon :
    regular_pentagon_constructible.2.1.val.IsQuadratic ∧
      evalPolyAlg pentagonCosPoly regular_pentagon_constructible.2.2.val = 0 :=
  ⟨regular_pentagon_constructible.2.1.property, regular_pentagon_constructible.2.2.property⟩

/-- Regression 8: Explicit height-`3` regular `17`-gon (`2 cos(2π/17)` root of degree-8 minimal poly). -/
private theorem test_regular_heptadecagon :
    regular_heptadecagon_constructible.2.1.val.IsQuadratic ∧
      evalPolyAlg heptadecagonCosPoly regular_heptadecagon_constructible.2.2.val = 0 :=
  ⟨regular_heptadecagon_constructible.2.1.property, regular_heptadecagon_constructible.2.2.property⟩

end TestPurelib.Algebra.Galois.Constructible
