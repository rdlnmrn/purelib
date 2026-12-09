module

public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Cast
import Purelib.Algebra.Galois.SolvableSeries

/-! Gaussian rational coefficients under extension of the real scalar field. -/

public section

namespace Purelib.Algebra.Galois

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)

/-- The real coordinate of the Gaussian natural cast certifies characteristic zero. -/
theorem charZero_canonical : CharZeroField Canonical := by
  intro n hn zero
  have real := congrArg Canonical.re zero
  rw [Purelib.Data.Gaussian.Cast.natCast_re] at real
  exact charZero_rational n hn real

/-- Extend a rational scalar map to Gaussian coefficients by retaining the real and imaginary components. -/
@[expose] def RingMap.gaussian {K : Type*} [CommRing K] (φ : RingMap Rational K) : RingMap Canonical (Pair K 1) where
  toFun z := ⟨φ.toFun z.re, φ.toFun z.im⟩
  map_zero := Pair.ext φ.map_zero φ.map_zero
  map_one := Pair.ext φ.map_one φ.map_zero
  map_add a b := Pair.ext (φ.map_add a.re b.re) (φ.map_add a.im b.im)
  map_neg a := Pair.ext (φ.map_neg a.re) (φ.map_neg a.im)
  map_mul a b := by
    apply Pair.ext
    · change φ.toFun (a.re * b.re - a.im * b.im) = _
      rw [φ.map_sub, φ.map_mul, φ.map_mul, Pair.mul_re, one_mul]
    · change φ.toFun (a.re * b.im + a.im * b.re) = _
      rw [φ.map_add, φ.map_mul, φ.map_mul]
      rfl

end Purelib.Algebra.Galois

end
