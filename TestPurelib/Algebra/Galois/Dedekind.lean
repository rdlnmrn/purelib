module

import Purelib.Algebra.Galois.Dedekind
import Purelib.Algebra.Modular.PrimeField

/-!
# Regressions for executable `𝔽_p` prime fields and Dedekind mod-`p` certificates
-/

namespace TestPurelib.Algebra.Galois.Dedekind

open Purelib.Algebra.Galois
open Purelib.Algebra.Modular.PrimeField

private theorem test_prime_inv_mod_7 :
    letI := primeFinField prime_seven
    (3 : Fin 7) * (3 : Fin 7)⁻¹ = 1 := by
  decide +kernel

private theorem test_fermat_little_mod_7 (x : Fin 7) :
    letI := primeFinField prime_seven
    x ^ 7 = x :=
  fermat_little prime_seven x

private theorem test_x5_sub_x_sub_1_mod2_mod3 :
    ddfDegrees prime_two (reducePolyInt prime_two x5SubXSub1Int) = [2, 3] ∧
    checkRabinIrred prime_three (reducePolyInt prime_three x5SubXSub1Int) = true :=
  ⟨x5_sub_x_sub_1_mod2_ddf.2, x5_sub_x_sub_1_mod3_irred.2.1⟩

private theorem test_x5_add_20x_add_16_a5 :
    (5 : Int) ^ 5 * 16 ^ 4 + 4 ^ 4 * 20 ^ 5 = 32000 ^ 2 ∧
    checkRabinIrred prime_three (reducePolyInt prime_three x5Add20XAdd16Int) = true ∧
    ddfDegrees prime_seven (reducePolyInt prime_seven x5Add20XAdd16Int) = [1, 1, 3] :=
  ⟨x5_add_20x_add_16_disc_square,
   x5_add_20x_add_16_mod3_mod7.2.1,
   x5_add_20x_add_16_mod3_mod7.2.2.2⟩

private theorem test_x5_sub_4x_add_2_mod3_mod7 :
    checkRabinIrred prime_three (reducePolyInt prime_three x5Sub4XAdd2Int) = true ∧
    ddfDegrees prime_seven (reducePolyInt prime_seven x5Sub4XAdd2Int) = [2, 3] :=
  ⟨x5_sub_4x_add_2_mod3_mod7.2.1, x5_sub_4x_add_2_mod3_mod7.2.2.2⟩

end TestPurelib.Algebra.Galois.Dedekind
