module

public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Same-index real coordinate programs

Each coordinate is included on the real Gaussian axis. Coordinate projection
can only decrease squared movement and quadrance, so both operations retain
the original geometric scale and uniform bound without a new sampler.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- Retain the actual real-coordinate readings on the real Gaussian axis.

The original error scale and uniform quadrance bound are unchanged. Each
movement is the real coordinate of the same original indexed movement.
-/
def realPart (source : GeometricApproximation) : GeometricApproximation where
  sample index := ⟨(source.sample index).re, 0⟩
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := by
    intro earlier later order
    have scalar : Gaussian.Norm.Basic.normSq
        ((⟨(source.sample later).re, 0⟩ : Canonical) - ⟨(source.sample earlier).re, 0⟩) =
          ((source.sample later).re - (source.sample earlier).re) ^ 2 := by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      change ((source.sample later).re - (source.sample earlier).re) *
        ((source.sample later).re - (source.sample earlier).re) + (0 - 0) * (0 - 0) = _
      ring1
    have bound := (Gaussian.Norm.Coordinates.re_sub_sq_le_normSq
      (source.sample later) (source.sample earlier)).trans_eq
        (Gaussian.Norm.Basic.normSq_eq_canonical (source.sample later - source.sample earlier)).symm
    exact scalar.trans_le (bound.trans (source.later_close order))
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded := by
    intro index
    have scalar : Gaussian.Norm.Basic.normSq (⟨(source.sample index).re, 0⟩ : Canonical) =
        ((source.sample index).re - (0 : Canonical).re) ^ 2 := by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (source.sample index).re * (source.sample index).re + 0 * 0 =
        ((source.sample index).re - 0) ^ 2
      ring1
    have bound := (Gaussian.Norm.Coordinates.re_sub_sq_le_normSq (source.sample index) 0).trans_eq
      (Gaussian.Norm.Basic.normSq_eq_canonical (source.sample index - 0)).symm
    have same := congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero (source.sample index))
    exact scalar.trans_le ((bound.trans_eq same).trans (source.sample_bounded index))

/-- The real-coordinate program reads that same original coordinate at its unchanged index. -/
theorem realPart_sample (source : GeometricApproximation) (index : Nat) :
    source.realPart.sample index = (⟨(source.sample index).re, 0⟩ : Canonical) := by rfl

/-- Retain the actual imaginary-coordinate readings on the real Gaussian axis.

The original error scale and uniform quadrance bound are unchanged. Each
movement is the imaginary coordinate of the same original indexed movement.
-/
def imaginaryPart (source : GeometricApproximation) : GeometricApproximation where
  sample index := ⟨(source.sample index).im, 0⟩
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := by
    intro earlier later order
    have nonnegative := Fraction.Order.Arithmetic.sq_nonneg_direct
      ((source.sample later - source.sample earlier).re)
    rewrite [_root_.pow_two] at nonnegative
    have scalar : Gaussian.Norm.Basic.normSq
        ((⟨(source.sample later).im, 0⟩ : Canonical) - ⟨(source.sample earlier).im, 0⟩) =
          0 + (source.sample later - source.sample earlier).im *
            (source.sample later - source.sample earlier).im := by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      change ((source.sample later).im - (source.sample earlier).im) *
        ((source.sample later).im - (source.sample earlier).im) + (0 - 0) * (0 - 0) =
          0 + ((source.sample later).im - (source.sample earlier).im) *
            ((source.sample later).im - (source.sample earlier).im)
      ring1
    have bound := Fraction.Order.Arithmetic.add_le_add_direct nonnegative
      (Fraction.Order.Basic.le_refl
        ((source.sample later - source.sample earlier).im * (source.sample later - source.sample earlier).im))
    have normRead := (Gaussian.Norm.Basic.normSq_eq_canonical
      (source.sample later - source.sample earlier)).symm
    exact scalar.trans_le ((bound.trans_eq normRead).trans (source.later_close order))
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded := by
    intro index
    have nonnegative := Fraction.Order.Arithmetic.sq_nonneg_direct (source.sample index).re
    rewrite [_root_.pow_two] at nonnegative
    have scalar : Gaussian.Norm.Basic.normSq (⟨(source.sample index).im, 0⟩ : Canonical) =
        0 + (source.sample index).im * (source.sample index).im := by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (source.sample index).im * (source.sample index).im + 0 * 0 = _
      ring1
    have bound := Fraction.Order.Arithmetic.add_le_add_direct nonnegative
      (Fraction.Order.Basic.le_refl ((source.sample index).im * (source.sample index).im))
    have normRead := (Gaussian.Norm.Basic.normSq_eq_canonical (source.sample index)).symm
    exact scalar.trans_le ((bound.trans_eq normRead).trans (source.sample_bounded index))

/-- The imaginary-coordinate program reads that same original coordinate at its unchanged index. -/
theorem imaginaryPart_sample (source : GeometricApproximation) (index : Nat) :
    source.imaginaryPart.sample index = (⟨(source.sample index).im, 0⟩ : Canonical) := by rfl

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
