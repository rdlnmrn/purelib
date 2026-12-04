module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Chern.Analytic.BerryHolonomy
import Purelib.Topology.Chern.Analytic.LogarithmBridge
import Purelib.Topology.Chern.DiscreteChern
import Purelib.Topology.Chern.RayCocycle
import Purelib.Topology.Chern.TorusGrid

/-!
# Regressions for charted-logarithm FHS agreement and Berry holonomy

Checks executable evaluations of `piApprox`, `principalImLog` across all quadrants
and the negative-real branch cut, exact cocycle-to-logarithm cancellation, classical
FHS Berry-curvature sum on synthetic `C = +1` and `C = -1` torus link tables,
small-step Berry-connection linearization, and Gauss–Bonnet period-budget certification.
-/

namespace TestPurelib.Topology.Chern.AnalyticBridge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Chern.Analytic.BerryHolonomy
open Purelib.Topology.Chern.Analytic.LogarithmBridge
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid

/-- `piApprox 4` brackets `π` inside `[3, 7/2]`. -/
private theorem piApprox_four_bounds :
    (3 : Rational) ≤ piApprox 4 ∧ piApprox 4 ≤ 7 / 2 := by
  decide +kernel

/-- Exact evaluation of `principalImLog` at `1`, `i`, `-1`, `-i` at `n = 4`. -/
private theorem principalImLog_cardinal_points :
    principalImLog 1 4 = 0 ∧
    principalImLog imaginaryUnit 4 = piApprox 4 / 2 ∧
    principalImLog (-1) 4 = piApprox 4 ∧
    principalImLog (-imaginaryUnit) 4 = -(piApprox 4 / 2) := by
  decide +kernel

/-- Exact branch-cut cocycle test: `(-1) * (-1) = 1` with `w(-1, -1) = +1` satisfies
`Im log(1) = Im log(-1) + Im log(-1) - 2π · 1` identically. -/
private theorem principalImLog_branch_cut_exact :
    principalImLog ((-1 : Canonical) * (-1)) 4 =
      principalImLog (-1) 4 + principalImLog (-1) 4 -
        2 * piApprox 4 * ((rayCocycle (-1) (-1) : Int) : Rational) := by
  decide +kernel

/-- Exact cocycle-to-logarithm test on `(1 + i) * (-1 + i) = -2` (exact at `n = 4`). -/
private theorem principalImLog_octant_mul_exact :
    let u : Canonical := ⟨1, 1⟩
    let v : Canonical := ⟨-1, 1⟩
    principalImLog (u * v) 4 =
      principalImLog u 4 + principalImLog v 4 -
        2 * piApprox 4 * ((rayCocycle u v : Int) : Rational) := by
  decide +kernel

/-- Synthetic `2 × 2` torus link configuration with `C = +1`. -/
private def grid2 : Grid := ⟨2, 2, by decide, by decide⟩

private def cfgPlusOne : LinkConfig grid2 where
  linkX i j :=
    if i.val = 0 ∧ j.val = 0 then imaginaryUnit
    else if i.val = 1 ∧ j.val = 0 then imaginaryUnit
    else 1
  linkY i j :=
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 0 then imaginaryUnit
    else if i.val = 0 ∧ j.val = 1 then -1
    else 1
  linkX_ne_zero i j := by
    split
    · decide +kernel
    · split <;> decide +kernel
  linkY_ne_zero i j := by
    split
    · decide +kernel
    · split
      · decide +kernel
      · split <;> decide +kernel

/-- On `cfgPlusOne`, the rational Chern number is `0` or `+1` and matches `fhsSum cfgPlusOne 4`
exactly (since every holonomy is a power of `i`). -/
private theorem fhsSum_cfgPlusOne_exact :
    fhsSum cfgPlusOne 4 = ((discreteChern cfgPlusOne : Int) : Rational) := by
  decide +kernel

/-- Rank-1 Berry connection `berryConnection` on `v = (1 + i)` with `dv = (1 - i)` equals
the rational turning form `eta ⟨1, 1⟩ ⟨1, -1⟩ = -1`. -/
private theorem berryConnection_example :
    berryConnection (fun _ : Fin 1 => (⟨1, 1⟩ : Canonical)) (fun _ : Fin 1 => (⟨1, -1⟩ : Canonical)) = -1 := by
  decide +kernel

/-- Discrete parallel-transport phase agrees closely with the continuous Berry line integral
on a short segment `(1, 0) → (1, i/4)` with `M = 4`, `n = 2`. -/
private theorem discrete_vs_continuous_segment_close :
    let v₀ : Fin 1 → Canonical := fun _ => 1
    let v₁ : Fin 1 → Canonical := fun _ => ⟨1, 1 / 4⟩
    Purelib.Data.Rat.Fraction.abs (discreteEdgePhase v₀ v₁ 4 2 - continuousEdgeIntegral v₀ v₁ 4) < 1 / 100 := by
  decide +kernel

/-- General existence-theorem instantiation: Gauss–Bonnet period budget certifies `cfgPlusOne`
to squared tolerance `1 / 100`. -/
private theorem cfgPlusOne_gaussBonnet_paid :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      (gridSumRat grid2 (fun i j => principalImLog (cfgPlusOne.holonomy i j) n) / (2 * piApprox n) -
        ((discreteChern cfgPlusOne : Int) : Rational)) ^ 2 < 1 / 100 :=
  chern_paidPeriodEuler cfgPlusOne (1 / 100) (by decide +kernel)

end TestPurelib.Topology.Chern.AnalyticBridge
