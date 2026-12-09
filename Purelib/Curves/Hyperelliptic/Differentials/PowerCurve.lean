module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Differentials.Basic
public import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Subtraction
import Purelib.Tactic.QuotientFreeOmega

/-!
# Standard and power-curve differential indices on the same double cover

The original odd/even degree certificate determines the computed ramification
divisor. The generic one-denominator family consequently has the retained
genus size. Explicit transports preserve the original curve, index value,
numerator exponent and denominator power in both directions.
-/

public section

namespace Purelib.Curves.Hyperelliptic

open Purelib.Curves
open Purelib.Data.Nat
open Purelib.Data.Fin

/-- The original odd-degree double cover has computed ramification divisor one. -/
theorem Basic.HyperellipticCurve.ramificationDivisor_of_odd {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) (degree : curve.polynomial.natDegree = 2 * genus + 1) :
    curve.ramificationDivisor = 1 := by
  have dividesMultiple := Divisibility.mul_right curve.ramificationDivisor_dvd_sheets genus
  have dividesDifference := Divisibility.sub curve.ramificationDivisor_dvd_degree dividesMultiple
  rw [degree, Subtraction.add_sub_cancel_left] at dividesDifference
  exact Divisibility.eq_one_of_dvd_one dividesDifference

/-- The original even-degree double cover has computed ramification divisor two. -/
theorem Basic.HyperellipticCurve.ramificationDivisor_of_even {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) (degree : curve.polynomial.natDegree = 2 * genus + 2) :
    curve.ramificationDivisor = 2 := by
  have twoDividesDegree : 2 ∣ curve.polynomial.natDegree := by
    refine ⟨genus + 1, ?_⟩
    rw [degree, Nat.mul_succ]
  have degreePositive : 0 < curve.polynomial.natDegree := by
    rw [degree]
    omega0
  have divisorPositive : 0 < curve.ramificationDivisor :=
    GCD.Extended.compute_gcd_positive_right 2 degreePositive
  have twoDividesDivisor : 2 ∣ curve.ramificationDivisor :=
    GCD.Extended.commonDivisor_dvd_compute_gcd 2 curve.polynomial.natDegree 2
      (Divisibility.refl 2) twoDividesDegree
  exact Nat.le_antisymm (Divisibility.le_of_dvd (by decide) curve.ramificationDivisor_dvd_sheets)
    (Divisibility.le_of_dvd divisorPositive twoDividesDivisor)

/-- The generic denominator family on the original double cover has its retained genus size. -/
theorem Basic.HyperellipticCurve.differentialCount_eq {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) : curve.differentialCount 1 = genus := by
  cases curve.degreeShape with
  | odd degree =>
      unfold Superelliptic.Curve.differentialCount
      rw [curve.ramificationDivisor_of_odd degree, Nat.one_mul, degree, Subtraction.add_sub_cancel_right]
      exact Division.mul_div_cancel_left _ (by decide)
  | even degree =>
      unfold Superelliptic.Curve.differentialCount
      rw [curve.ramificationDivisor_of_even degree, Nat.one_mul, degree, Subtraction.add_sub_cancel_right]
      exact Division.mul_div_cancel_left _ (by decide)

/-- The complete generic differential index dimension equals the original double-cover genus. -/
theorem Basic.HyperellipticCurve.differentialDimension_eq {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) : curve.differentialDimension = genus :=
  curve.differentialCount_eq

/-- Retain a standard differential index on its original double-cover curve.

The original curve becomes the nominal parent of the generic family index.
Its degree certificate transports the same bounded standard index. -/
@[expose] def Differentials.Basic.Differential.onCurve {genus : Nat}
    (differential : Differentials.Basic.Differential genus) (curve : Basic.HyperellipticCurve genus) :
    Superelliptic.Differential curve :=
  ⟨Fin.cast curve.differentialDimension_eq.symm differential.index⟩

/-- Recover a standard index from a generic differential on that same original curve.

The curve's retained genus certificate supplies the reverse bound equality.
The original consecutive index value is preserved. -/
@[expose] def Differentials.Basic.Differential.ofCurve {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) (differential : Superelliptic.Differential curve) :
    Differentials.Basic.Differential genus :=
  ⟨Fin.cast curve.differentialDimension_eq differential.index⟩

/-- Standard-to-curve transport preserves the original consecutive index value. -/
theorem Differentials.Basic.Differential.onCurve_index_value {genus : Nat}
    (differential : Differentials.Basic.Differential genus) (curve : Basic.HyperellipticCurve genus) :
    (differential.onCurve curve).index.val = differential.index.val := rfl

/-- Standard-to-curve transport preserves the original numerator exponent. -/
theorem Differentials.Basic.Differential.onCurve_exponent {genus : Nat}
    (differential : Differentials.Basic.Differential genus) (curve : Basic.HyperellipticCurve genus) :
    (differential.onCurve curve).exponent = differential.exponent :=
  Family.Index.entry_single_val (differential.onCurve curve)

/-- Standard-to-curve transport retains denominator power one. -/
theorem Differentials.Basic.Differential.onCurve_denominatorPower {genus : Nat}
    (differential : Differentials.Basic.Differential genus) (curve : Basic.HyperellipticCurve genus) :
    (differential.onCurve curve).denominatorPower = 1 := by
  change (differential.onCurve curve).family.val + 1 = 1
  rw [Family.Index.family_single]

/-- Transporting a standard index to its original curve and back recovers that index exactly. -/
theorem Differentials.Basic.Differential.ofCurve_onCurve {genus : Nat}
    (differential : Differentials.Basic.Differential genus) (curve : Basic.HyperellipticCurve genus) :
    ofCurve curve (differential.onCurve curve) = differential := by
  cases differential
  rfl

/-- Transporting a curve-owned index to the standard family and back preserves its original curve owner. -/
theorem Differentials.Basic.Differential.onCurve_ofCurve {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) (differential : Superelliptic.Differential curve) :
    (ofCurve curve differential).onCurve curve = differential := by
  cases differential
  rfl

end Purelib.Curves.Hyperelliptic
