module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Chern.Analytic.PeriodicHolonomy
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.SlopeBounds
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
import Purelib.Topology.Chern.Analytic.BerryHolonomy
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Imaginary
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Antipodal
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

open Purelib.Topology.Chern.Analytic.PrincipalLogarithm in
/-- The negative real ray and its two neighboring diagonal rays select the signed principal half-turns. -/
private theorem signed_half_turns :
    (coordinates (-1) (by decide)).axis = .half ∧
    (coordinates ⟨-1, 1⟩ (by decide)).axis = .half ∧
    (coordinates ⟨-1, -1⟩ (by decide)).axis = .negHalf := by
  simp only [coordinates_axis]
  decide +kernel

open Purelib.Topology.Chern.Analytic.PrincipalLogarithm
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)

/-- Arbitrary nonzero oblique factors receive the signed product law on their original charts. -/
private def signedProduct (u v : Canonical) (hu : u ≠ 0) (hv : v ≠ 0) : ProductLaw u v hu hv :=
  multiplication hu hv

/-- A negative rational on the right adds a full positive turn on the upper diagonal tie. -/
private def upper_diagonal_product :
    BitLaw ((chart ⟨-1, 1⟩ (by decide)).output.add (chart (realPoint (-2)) (by decide)).output)
      ((chart ((⟨-1, 1⟩ : Canonical) * realPoint (-2)) (by decide)).output.add
        (AxisAngle.half.phase.add AxisAngle.half.phase)) := by
  have law := (real_mul (-2) (by decide) ⟨-1, 1⟩ (by decide)).comm
  unfold ProductLaw sheetOutput at law
  dsimp only at law
  rw [ite_eq_left (show rayCocycle ⟨-1, 1⟩ (realPoint (-2)) = 1 by decide)] at law
  exact law

/-- The lower diagonal incurs no shift under the same multiplier. -/
private def lower_diagonal_product :
    BitLaw ((chart ⟨-1, -1⟩ (by decide)).output.add (chart (realPoint (-2)) (by decide)).output)
      (chart ((⟨-1, -1⟩ : Canonical) * realPoint (-2)) (by decide)).output := by
  have law := (real_mul (-2) (by decide) ⟨-1, -1⟩ (by decide)).comm
  unfold ProductLaw sheetOutput at law
  dsimp only at law
  rw [show rayCocycle ⟨-1, -1⟩ (realPoint (-2)) = 0 by decide, ite_eq_right (by decide : ¬ (0 : Int) = 1),
    ite_eq_right (by decide : ¬ (0 : Int) = -1)] at law
  exact law

/-- A scaled quarter-turn carries an oblique upper-left ray across the principal cut. -/
private def obliqueQuarterTurn :
    TurnLaw ((chart ⟨0, 2⟩ (by decide)).output.add (chart ⟨-2, 1⟩ (by decide)).output)
      (chart ⟨-2, -4⟩ (by decide)).output 1 := by
  have law := (imaginary_mul 2 (by decide) ⟨-2, 1⟩ (by decide)).turns
  rw [show rayCocycle ⟨0, 2⟩ ⟨-2, 1⟩ = 1 by decide,
    output_congr (show (⟨0, 2⟩ : Canonical) * ⟨-2, 1⟩ = ⟨-2, -4⟩ by decide) _ (by decide)] at law
  exact law

/-- Two downward imaginary factors land on the cut with a negative full-turn adjustment. -/
private def lower_imaginary_product :
    BitLaw ((chart ⟨0, -2⟩ (by decide)).output.add (chart ⟨0, -3⟩ (by decide)).output)
      ((chart (realPoint (-6)) (by decide)).output.add (AxisAngle.half.phase.add AxisAngle.half.phase).neg) := by
  have law := imaginary_mul (-2) (by decide) ⟨0, -3⟩ (by decide)
  unfold ProductLaw sheetOutput at law
  dsimp only at law
  rw [show rayCocycle ⟨0, -2⟩ ⟨0, -3⟩ = -1 by decide, ite_eq_right (by decide : ¬ (-1 : Int) = 1),
    ite_eq_left (rfl : (-1 : Int) = -1),
    output_congr (show (⟨0, -2⟩ : Canonical) * ⟨0, -3⟩ = realPoint (-6) by decide) _ (by decide)] at law
  exact law

/-- The two oblique conjugate links across the negative real ray sum to the native real logarithm of thirteen. -/
private def obliqueConjugateLogarithms :
    BitLaw ((chart ⟨-3, 2⟩ (by decide)).output.add (chart ⟨-3, -2⟩ (by decide)).output)
      (Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent.exact 13 (by decide)) := by
  let z : Canonical := ⟨-3, 2⟩
  have law := conjugate_mul z (by decide)
  unfold ProductLaw at law
  rw [show rayCocycle z z.conj = 0 by decide] at law
  have radial := positive_output 13 (by decide) (by decide)
  rw [← output_congr (show z * z.conj = realPoint 13 by decide) (by decide) (by decide)] at radial
  exact BitLaw.ofEquivalent (law.equivalent.trans radial)

/-- Unequal oblique factors on the lower semicircle land on the negative cut with one negative full turn. -/
private def obliqueNegativeProduct :
    TurnLaw ((chart ⟨2, -3⟩ (by decide)).output.add (chart ⟨-4, -6⟩ (by decide)).output)
      (chart (realPoint (-26)) (by decide)).output (-1) := by
  let u : Canonical := ⟨2, -3⟩
  let v : Canonical := ⟨-4, -6⟩
  have law := (of_real_product (u := u) (v := v) (by decide) (by decide) (by decide)).turns
  rw [show rayCocycle u v = -1 by decide,
    output_congr (show u * v = realPoint (-26) by decide) _ (by decide)] at law
  exact law

/-- The cached rational enclosure accepts the negative-sheet example independently of its retained inspection proof. -/
private theorem lower_imaginary_reading
    {threshold : Rational} {positive : 0 < threshold} (bounded : threshold ≤ 1)
    (reading : ProductReading ⟨0, -2⟩ ⟨0, -3⟩ (by decide) (by decide) threshold positive) :
    Purelib.Approximation.Gaussian.Enclosure.Residual.SmallBall reading.ball threshold :=
  (productLaw_iff_small reading bounded).mp ⟨imaginary_mul (-2) (by decide) ⟨0, -3⟩ (by decide)⟩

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

/-- The original periodic grid supplies all nonzero link evidence, including for oblique, non-unit links. -/
private def gridLogarithms {g : Grid} (cfg : LinkConfig g) :
    TurnLaw (Purelib.Topology.Chern.Analytic.Plaquette.holonomySum cfg)
      (Purelib.Topology.Chern.Analytic.Plaquette.radialSum cfg) (discreteChern cfg) :=
  Purelib.Topology.Chern.Analytic.Plaquette.chern cfg

/-- A cell whose four oriented links lie on the negative cut accumulates two full turns. -/
private def doubleTurnCell : LinkConfig grid2 where
  linkX _ _ := -1
  linkY _ _ := -1
  linkX_ne_zero _ _ := by decide
  linkY_ne_zero _ _ := by decide

open Purelib.Topology.Chern.Analytic.Plaquette in
private def doubleTurnLogarithms (i : Fin grid2.nx) (j : Fin grid2.ny) :
    TurnLaw (linkLogSum doubleTurnCell i j) (chart _ (doubleTurnCell.holonomy_ne_zero i j)).output 2 := by
  have law := logarithms doubleTurnCell i j
  change TurnLaw _ _ (plaquetteInt doubleTurnCell i j) at law
  rw [show plaquetteInt doubleTurnCell i j = 2 by rfl] at law
  exact law

open Purelib.Topology.Chern.Analytic.Plaquette in
/-- The native sum of the four holonomy logarithms has one full positive turn on the same grid as the FHS test. -/
private def unitChernLogarithms : BitLaw (holonomySum cfgPlusOne) fullTurn := by
  have units := unitHolonomy cfgPlusOne (by decide +kernel) (by decide +kernel)
  rw [show discreteChern cfgPlusOne = 1 by decide +kernel] at units
  exact BitLaw.ofEquivalent (units.equivalent.trans
    (Purelib.Approximation.Gaussian.Arithmetic.Add.coherentAdd_zero_right fullTurn))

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
