module

import Purelib.Dynamics.Interval.AlgebraicCoeff
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Regressions for quadratic-field Period Three and the `r = 1 + √8` window opening

Exercises the quantified arbitrary-`n` `AlgebraicCoeff.construct` contract, the exact
`r = 1 + √8` logistic saddle-node 3-cycle and `λ ≃ 1` multiplier identity, and concrete
computational witnesses for periods 1, 2, 3, and 4.
-/

namespace TestPurelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Dynamics.Interval.AlgebraicCoeff

/-- Quantified contract: any certified `QuadInput` yields a prime period-`n` algebraic orbit
with derived realness, modular periodicity, and exact prime-period divisibility for every `n > 0`. -/
def testQuantifiedContract (input : QuadInput) (n : Nat) (nPos : 0 < n) :
    let orb := construct input n nPos
    NamedEquivalent (orb.orbit n).name orb.point.name ×
    (∀ i j, i < j → j < n → Strict (orb.orbit i) (orb.orbit j) ⊕ Strict (orb.orbit j) (orb.orbit i)) ×
    PLift (∀ m, NamedEquivalent (orb.orbit m).name orb.point.name → n ∣ m) := by
  let _ := input.p1Real
  let _ := input.p2Real
  let _ := @QuadInput.ofThreeCycle
  let orb := construct input n nPos
  let _ := orb.iterate_mod_period
  refine ⟨?_, orb.separated, ⟨fun m hRet => orb.period_dvd_of_returns nPos m hRet⟩⟩
  have hP := orb.periodic 0
  rw [Nat.zero_add, orb.orbitZero] at hP
  exact hP

/-- Exact saddle-node multiplier identity `f_r'(x0) · f_r'(x1) · f_r'(x2) ≃ 1` at `r = 1 + √8`. -/
def testWindowMultiplierEqOne (_ : Unit := ()) :
    NamedEquivalent
      (((logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot0.1).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot1.1)).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot2.1)).name
      (Coherence.exact 1).name :=
  windowOpening_multiplier_eq_one

/-- Quantified window-opening contract: `f_r(x) = (1 + √8) x (1 - x)` has a certified prime
period-`n` orbit for every `n > 0`. -/
def testWindowAllPeriods (n : Nat) (nPos : 0 < n) :
    QuadPeriodicOrbit sqrtTwoSpec logisticWindow n :=
  windowOrbit n nPos

/-- Certified fixed point (period 1) at `r = 1 + √8`. -/
def testWindowPeriod1 (_ : Unit := ()) : QuadPeriodicOrbit sqrtTwoSpec logisticWindow 1 :=
  windowOrbit 1 (Nat.succ_pos 0)

/-- Certified prime period-2 orbit at `r = 1 + √8`. -/
def testWindowPeriod2 (_ : Unit := ()) : QuadPeriodicOrbit sqrtTwoSpec logisticWindow 2 :=
  windowOrbit 2 (Nat.succ_pos 1)

/-- Certified prime period-3 saddle-node orbit at `r = 1 + √8`. -/
def testWindowPeriod3 (_ : Unit := ()) : QuadPeriodicOrbit sqrtTwoSpec logisticWindow 3 :=
  windowOrbit 3 (Nat.succ_pos 2)

/-- Certified prime period-4 orbit at `r = 1 + √8`. -/
def testWindowPeriod4 (_ : Unit := ()) : QuadPeriodicOrbit sqrtTwoSpec logisticWindow 4 :=
  windowOrbit 4 (Nat.succ_pos 3)

/-- Fast executable runtime check exercising `windowRoot0`, `windowRoot1`, `windowRoot2`,
exact cycle separation, the `λ ≃ 1` tangent-bifurcation multiplier identity, and period-3 orbit
construction at `r = 1 + √8`. -/
public def check : IO Unit := do
  let o3 := testWindowPeriod3 ()
  let _ := testWindowMultiplierEqOne ()
  unless 0 < windowInput.lt01.gap && 0 < windowInput.lt12.gap do
    throw (IO.userError "AlgebraicCoeff: window 3-cycle gaps not positive")
  match o3.separated 0 1 (by omega0) (by omega0) with
  | .inl lt =>
    unless 0 < lt.gap do
      throw (IO.userError "AlgebraicCoeff: period-3 step-01 separation gap not positive")
  | .inr gt =>
    unless 0 < gt.gap do
      throw (IO.userError "AlgebraicCoeff: period-3 step-01 separation gap not positive")
  match o3.separated 0 2 (by omega0) (by omega0) with
  | .inl lt =>
    unless 0 < lt.gap do
      throw (IO.userError "AlgebraicCoeff: period-3 step-02 separation gap not positive")
  | .inr gt =>
    unless 0 < gt.gap do
      throw (IO.userError "AlgebraicCoeff: period-3 step-02 separation gap not positive")
  let s0 := (Name.Sampling.approximation o3.point.name).sample 0
  unless 0 < s0.re && s0.re < 1 do
    throw (IO.userError "AlgebraicCoeff: period-3 sample outside (0, 1)")

end TestPurelib.Dynamics.Interval.AlgebraicCoeff
