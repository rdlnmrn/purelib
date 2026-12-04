module

public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Modular.Fin
public import Purelib.Algebra.Ring.Basic
public import Purelib.Algebra.Semiring.Nat
public import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Shared explicit-field construction for finite prime residue carriers

Given a nonzero modulus `p` and an executable total reciprocal function on
`Fin p` satisfying `inv 0 = 0` and `a * inv a = 1` for every nonzero `a`, this
module derives the `ExplicitField` and `Nontrivial` instances directly from
`Purelib.Algebra.Modular.Fin.finCommRing` without brute-force checking of ring
or product laws over `p^2` or `p^3` tuples.
-/

namespace Purelib.Algebra.Field.Finite.Prime

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- Construct the executable `ExplicitField` structure on `Fin p` from a total reciprocal function.

The underlying ring operations come from `Modular.Fin.finCommRing`, while
multiplication nonvanishing, inverse nonvanishing and inverse negation follow
algebraically from the supplied cancellation witness. -/
@[expose, reducible] def explicitFieldOfInverse (p : Nat) [NeZero p]
    (inv : Fin p → Fin p)
    (one_ne_zero : (1 : Fin p) ≠ 0)
    (inv_zero : inv 0 = 0)
    (mul_inv_cancel : ∀ a : Fin p, a ≠ 0 → a * inv a = 1) : ExplicitField (Fin p) :=
  letI : CommRing (Fin p) := Modular.Fin.finCommRing p
  letI : Inv (Fin p) := ⟨inv⟩
  letI : Div (Fin p) := ⟨fun left right => left * right⁻¹⟩
  { toCommRing := inferInstance
    toInv := inferInstance
    toDiv := inferInstance
    div_eq_mul_inv := fun _ _ => rfl
    mul_inv_cancel := mul_inv_cancel
    mul_ne_zero := fun {a b} ha hb hab => by
      have step : inv a * (a * b) = inv a * 0 := congrArg (inv a * ·) hab
      have lhs : inv a * (a * b) = b := by
        rw [← Modular.Fin.fin_mul_assoc, Modular.Fin.fin_mul_comm (inv a) a,
          mul_inv_cancel a ha, Modular.Fin.fin_one_mul]
      rw [lhs, Modular.Fin.fin_mul_zero] at step
      exact hb step
    inv_ne_zero := fun {a} ha hinv => by
      change inv a = 0 at hinv
      have h1 : a * inv a = 1 := mul_inv_cancel a ha
      rw [hinv, Modular.Fin.fin_mul_zero] at h1
      exact one_ne_zero h1.symm
    inv_neg := fun a => by
      by_cases ha : a = 0
      · subst ha
        have negZero : -(0 : Fin p) = 0 := by
          have h := Modular.Fin.fin_neg_add_cancel (0 : Fin p)
          rwa [Modular.Fin.fin_add_zero] at h
        change inv (-(0 : Fin p)) = -(inv 0)
        rw [negZero, inv_zero, negZero]
      · have negNe : -a ≠ 0 := fun hneg => by
          have h := Modular.Fin.fin_neg_add_cancel a
          rw [hneg, Modular.Fin.fin_zero_add] at h
          exact ha h
        have hNegInv : (-a) * inv (-a) = 1 := mul_inv_cancel (-a) negNe
        have hProd : (-a) * -(inv a) = 1 := by
          have cancelA : (-a) * -(inv a) + a * -(inv a) = 0 := by
            rw [← Modular.Fin.fin_right_distrib, Modular.Fin.fin_neg_add_cancel,
              Modular.Fin.fin_zero_mul]
          have cancelInv : a * -(inv a) + a * inv a = 0 := by
            rw [← Modular.Fin.fin_left_distrib, Modular.Fin.fin_neg_add_cancel,
              Modular.Fin.fin_mul_zero]
          have hSum : (-a) * -(inv a) + a * -(inv a) + a * inv a = a * inv a := by
            rw [cancelA, Modular.Fin.fin_zero_add]
          rw [Modular.Fin.fin_add_assoc, cancelInv, Modular.Fin.fin_add_zero] at hSum
          exact hSum.trans (mul_inv_cancel a ha)
        have hEq : (-a) * inv (-a) = (-a) * -(inv a) := hNegInv.trans hProd.symm
        have hMul := congrArg (-(inv a) * ·) hEq
        have lhs : -(inv a) * ((-a) * inv (-a)) = inv (-a) := by
          rw [← Modular.Fin.fin_mul_assoc, Modular.Fin.fin_mul_comm (-(inv a)) (-a),
            hProd, Modular.Fin.fin_one_mul]
        have rhs : -(inv a) * ((-a) * -(inv a)) = -(inv a) := by
          rw [← Modular.Fin.fin_mul_assoc, Modular.Fin.fin_mul_comm (-(inv a)) (-a),
            hProd, Modular.Fin.fin_one_mul]
        change inv (-a) = -(inv a)
        rw [lhs, rhs] at hMul
        exact hMul }

/-- Construct `Nontrivial (Fin p)` from a witness that `0 ≠ 1`. -/
theorem nontrivialOfZeroNeOne (p : Nat) [NeZero p]
    (zero_ne_one : (0 : Fin p) ≠ 1) : Nontrivial (Fin p) :=
  ⟨0, 1, zero_ne_one⟩

/-- The natural cast of the modulus `p` vanishes in `Fin p` under `Modular.Fin.finCommRing`. -/
theorem modulus_cast_eq_zero (p : Nat) [NeZero p] :
    letI := Modular.Fin.finCommRing p
    (p : Fin p) = 0 := by
  let := Modular.Fin.finCommRing p
  rw [Modular.Fin.natCast_eq_ofNat]
  apply Fin.ext
  exact Nat.mod_self p

end

end Purelib.Algebra.Field.Finite.Prime
