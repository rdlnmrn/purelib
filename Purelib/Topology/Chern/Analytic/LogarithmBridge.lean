module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Argument
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.ArgumentRotation
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.ArgumentEnclosure
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Rounding.Floor.Bounds
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Finite polygon and Cayley readings of the principal logarithm and the rational FHS curvature sum. -/

namespace Purelib.Topology.Chern.Analytic.LogarithmBridge

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Field renaming mul_ne_zero_direct → g_mul_ne_zero_direct
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid

private theorem rat_abs_sub_triangle (x y z : Rational) :
    Fraction.abs (x - z) ≤ Fraction.abs (x - y) + Fraction.abs (y - z) := by
  have heq : x - z = (x - y) + (y - z) := by ring1
  rw [heq]
  exact abs_add_le_direct (x - y) (y - z)

/-- The polygon approximation to pi at the requested finite depth. -/
@[expose] public def piApprox (n : Nat) : Rational := PrincipalLogarithm.polygonPi n

/-- The rational polygon readings lie between three and fifty-three sixteenths at every finite stage. -/
public theorem piApprox_bounds (n : Nat) :
    3 ≤ piApprox n ∧ piApprox n ≤ 53 / 16 :=
  PrincipalLogarithm.polygonPi_bounds n

/-- Finite principal argument with the positive half-turn on the negative real ray.

The selected octant retains its polygon phase. Its transverse angle uses two Cayley steps
in the interior and the signed polygon eighth-turn on either diagonal. -/
@[expose] public def principalImLog (z : Canonical) (n : Nat) : Rational := PrincipalLogarithm.argument z n

/-- The positive imaginary unit has exactly one quarter-turn of argument at every stage. -/
public theorem principalImLog_i (n : Nat) : principalImLog imaginaryUnit n = piApprox n / 2 :=
  PrincipalLogarithm.argument_i n

/-- Conjugate arguments sum to their exact signed cut correction at every finite depth. -/
public theorem principalImLog_conj_exact (z : Canonical) (n : Nat) :
    principalImLog z n + principalImLog (conj z) n =
      2 * piApprox n * ((rayCocycle z (conj z) : Int) : Rational) := PrincipalLogarithm.argument_conj z n

/-- Quarter-turn rotation preserves the finite argument exactly up to its signed cut correction. -/
public theorem principalImLog_mul_i_exact {z : Canonical} (hz : z ≠ 0) (n : Nat) :
    principalImLog (imaginaryUnit * z) n =
      principalImLog imaginaryUnit n + principalImLog z n - 2 * piApprox n * ((rayCocycle imaginaryUnit z : Int) :
        Rational) := PrincipalLogarithm.argument_mul_i hz n

/-- Quantitative cocycle-to-logarithm law at every positive depth for all nonzero Gaussian rational pairs. -/
public theorem principalImLog_mul_rayCocycle_rate {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n -
          2 * piApprox n * ((rayCocycle u v : Int) : Rational))) ≤ C / (n : Rational) :=
  ⟨95 / 4, by decide +kernel, fun _ hn => PrincipalLogarithm.argument_mul_rate hu hv hn⟩

/-- **Cocycle-to-logarithm identity:**
for all `u, v ∈ ℚ(i)ˣ` and every requested rational accuracy `ε > 0`, there is an explicit `N₀`
such that for all `n ≥ N₀`,
`|Im log_n(u v) - (Im log_n(u) + Im log_n(v) - 2 π_n · w(u, v))| < ε`. -/
public theorem principalImLog_mul_rayCocycle {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0)
    (eps : Rational) (heps : 0 < eps) :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      Fraction.abs (principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n -
          2 * piApprox n * ((rayCocycle u v : Int) : Rational))) < eps := by
  obtain ⟨C, _, hrate⟩ := principalImLog_mul_rayCocycle_rate hu hv
  let threshold := (Rounding.Floor.floor (C / eps)).toNat + 1
  refine ⟨threshold, Nat.succ_pos _, fun n hn => ?_⟩
  have hnPos := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn
  exact (hrate n hnPos).trans_lt ((Rounding.Floor.Bounds.div_natCast_lt_iff heps hnPos).mpr hn)

/-! ## FHS curvature sums on the periodic torus -/

public section

/-- Structural finite rational sum over `Fin n`. -/
@[expose] def finSumRat : ∀ {n : Nat}, (Fin n → Rational) → Rational
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumRat (fun j => f j.succ)

/-- Double finite rational sum over a periodic torus grid `g`. -/
@[expose] def gridSumRat (g : Grid) (f : Fin g.nx → Fin g.ny → Rational) : Rational :=
  finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => f i j))

/-- Classical Fukui–Hatsugai–Suzuki (FHS) Berry-curvature sum evaluated at chart depth `n`:
`(1 / (2 π_n)) ∑_□ Im log_n(h_□)`. -/
@[expose] def fhsSum {g : Grid} (cfg : LinkConfig g) (n : Nat) : Rational :=
  (1 / (2 * piApprox n)) * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n)

end

private theorem finSumRat_congr : ∀ {n : Nat} {f g : Fin n → Rational},
    (∀ i, f i = g i) → finSumRat f = finSumRat g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + finSumRat (fun j => f j.succ) = g 0 + finSumRat (fun j => g j.succ)
      rw [h 0, finSumRat_congr (fun j => h j.succ)]

private theorem finSumRat_add : ∀ {n : Nat} (f g : Fin n → Rational),
    finSumRat (fun i => f i + g i) = finSumRat f + finSumRat g
  | 0, _, _ => by change (0 : Rational) = 0 + 0; ring1
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSumRat (fun j => f j.succ + g j.succ) =
        (f 0 + finSumRat (fun j => f j.succ)) + (g 0 + finSumRat (fun j => g j.succ))
      rw [finSumRat_add (fun j => f j.succ) (fun j => g j.succ)]; ring1

private theorem finSumRat_sub : ∀ {n : Nat} (f g : Fin n → Rational),
    finSumRat (fun i => f i - g i) = finSumRat f - finSumRat g
  | 0, _, _ => by change (0 : Rational) = 0 - 0; ring1
  | _ + 1, f, g => by
      change (f 0 - g 0) + finSumRat (fun j => f j.succ - g j.succ) =
        (f 0 + finSumRat (fun j => f j.succ)) - (g 0 + finSumRat (fun j => g j.succ))
      rw [finSumRat_sub (fun j => f j.succ) (fun j => g j.succ)]; ring1

private theorem finSumRat_mul_left : ∀ {n : Nat} (c : Rational) (f : Fin n → Rational),
    finSumRat (fun i => c * f i) = c * finSumRat f
  | 0, c, _ => by change (0 : Rational) = c * 0; ring1
  | _ + 1, c, f => by
      change c * f 0 + finSumRat (fun j => c * f j.succ) = c * (f 0 + finSumRat (fun j => f j.succ))
      rw [finSumRat_mul_left c (fun j => f j.succ)]; ring1

private theorem finSumRat_intCast : ∀ {n : Nat} (f : Fin n → Int),
    finSumRat (fun i => ((f i : Int) : Rational)) = ((finSumInt f : Int) : Rational)
  | 0, _ => by change (0 : Rational) = ((0 : Int) : Rational); decide +kernel
  | _ + 1, f => by
      change ((f 0 : Int) : Rational) + finSumRat (fun j => ((f j.succ : Int) : Rational)) =
        (((f 0 + finSumInt (fun j => f j.succ) : Int) : Rational))
      rw [finSumRat_intCast (fun j => f j.succ), Fraction.Cast.intCast_add_direct]

private theorem finSumRat_snoc : ∀ {n : Nat} (f : Fin (n + 1) → Rational),
    finSumRat f = finSumRat (fun i : Fin n => f i.castSucc) + f (Fin.last n)
  | 0, f => by
      change f 0 + 0 = 0 + f (Fin.last 0)
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]; ring1
  | n + 1, f => by
      change f 0 + finSumRat (fun j : Fin (n + 1) => f j.succ) =
        (f 0 + finSumRat (fun j : Fin n => f j.succ.castSucc)) + f (Fin.last (n + 1))
      rw [finSumRat_snoc (fun j : Fin (n + 1) => f j.succ)]
      have h1 : ∀ j : Fin n, j.castSucc.succ = j.succ.castSucc := fun j => Fin.ext rfl
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [finSumRat_congr (fun j => congrArg f (h1 j)), h2]; ring1

private theorem finSumRat_shift {n : Nat} (hn : 0 < n) (f : Fin n → Rational) :
    finSumRat (fun i : Fin n => f (finNext hn i)) = finSumRat f := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
      rw [finSumRat_snoc (fun i : Fin (m + 1) => f (finNext hn i))]
      have hcast : ∀ i : Fin m, finNext hn i.castSucc = i.succ := fun i => by
        apply Fin.ext
        change (i.val + 1) % (m + 1) = i.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      have hlast : finNext hn (Fin.last m) = (0 : Fin (m + 1)) := by
        apply Fin.ext
        change (m + 1) % (m + 1) = 0
        exact Nat.mod_self (m + 1)
      rw [finSumRat_congr (fun i => congrArg f (hcast i)), hlast]
      change finSumRat (fun i : Fin m => f i.succ) + f 0 = f 0 + finSumRat (fun i : Fin m => f i.succ)
      ring1

private theorem finSumRat_abs_le_const : ∀ {n : Nat} (f : Fin n → Rational) (b : Rational),
    (∀ i, Fraction.abs (f i) ≤ b) →
    Fraction.abs (finSumRat f) ≤ (n : Rational) * b
  | 0, _, b, _ => by
      change Fraction.abs (0 : Rational) ≤ ((0 : Nat) : Rational) * b
      rw [abs_of_nonnegative (Basic.le_refl 0)]
      exact (show (0 : Rational) = (0 : Rational) * b by ring1).le
  | k + 1, f, b, hb => by
      change Fraction.abs (f 0 + finSumRat (fun j => f j.succ)) ≤ ((k + 1 : Nat) : Rational) * b
      have ih := finSumRat_abs_le_const (fun j => f j.succ) b (fun j => hb j.succ)
      have hsum := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (hb 0) ih)
      rw [Nat.cast_succ]
      exact hsum.trans_eq (by ring1)

/-- Per-plaquette geometric logarithm error bound at every finite depth `n`:
`|Im log_n(u₁ u₂ u₃ u₄) - (∑ Im log_n(u_k) - 2π_n n_□)| ≤ (285 / 2) * (1 / 2) ^ n`. -/
private theorem plaquette_imLog_geometric {u1 u2 u3 u4 : Canonical}
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) (h4 : u4 ≠ 0) (n : Nat) :
    Fraction.abs (principalImLog (u1 * u2 * u3 * u4) n -
      (principalImLog u1 n + principalImLog u2 n + principalImLog u3 n + principalImLog u4 n -
        2 * piApprox n * ((plaquetteCocycle u1 u2 u3 u4 : Int) : Rational))) ≤
      (285 / 2) * (1 / 2 : Rational) ^ n := by
  have h12 := g_mul_ne_zero_direct h1 h2
  have h123 := g_mul_ne_zero_direct h12 h3
  have hb1 := PrincipalLogarithm.argument_mul_geometric h1 h2 n
  have hb2 := PrincipalLogarithm.argument_mul_geometric h12 h3 n
  have hb3 := PrincipalLogarithm.argument_mul_geometric h123 h4 n
  have hpc : ((plaquetteCocycle u1 u2 u3 u4 : Int) : Rational) =
      ((rayCocycle u1 u2 : Int) : Rational) +
      ((rayCocycle (u1 * u2) u3 : Int) : Rational) +
      ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational) := by
    unfold plaquetteCocycle
    rw [Fraction.Cast.intCast_add_direct, Fraction.Cast.intCast_add_direct]
  rw [hpc]
  let e3 := principalImLog ((u1 * u2 * u3) * u4) n -
    (principalImLog (u1 * u2 * u3) n + principalImLog u4 n -
      2 * piApprox n * ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational))
  let e2 := principalImLog ((u1 * u2) * u3) n -
    (principalImLog (u1 * u2) n + principalImLog u3 n -
      2 * piApprox n * ((rayCocycle (u1 * u2) u3 : Int) : Rational))
  let e1 := principalImLog (u1 * u2) n -
    (principalImLog u1 n + principalImLog u2 n -
      2 * piApprox n * ((rayCocycle u1 u2 : Int) : Rational))
  have hdecomp : principalImLog (u1 * u2 * u3 * u4) n -
      (principalImLog u1 n + principalImLog u2 n + principalImLog u3 n + principalImLog u4 n -
        2 * piApprox n * (((rayCocycle u1 u2 : Int) : Rational) +
          ((rayCocycle (u1 * u2) u3 : Int) : Rational) +
          ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational))) =
      e3 + e2 + e1 := by
    dsimp only [e1, e2, e3]; ring1
  rw [hdecomp]
  have htr1 := abs_add_le_direct (e3 + e2) e1
  have htr2 := abs_add_le_direct e3 e2
  have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hb3 hb2) hb1
  exact (htr1.trans (Arithmetic.add_le_add_right_direct htr2 _)).trans (hsum.trans_eq (by
    calc ((95 / 2 : Rational) * (1 / 2 : Rational) ^ n + (95 / 2) * (1 / 2 : Rational) ^ n) +
          (95 / 2) * (1 / 2 : Rational) ^ n
        = ((95 / 2 : Rational) + 95 / 2 + 95 / 2) * (1 / 2 : Rational) ^ n := by ring1
      _ = (285 / 2) * (1 / 2 : Rational) ^ n := by
          rw [show (95 / 2 : Rational) + 95 / 2 + 95 / 2 = 285 / 2 by decide +kernel]))

private theorem finSumRat_zero_eq : ∀ n : Nat,
    (0 : Rational) = finSumRat (fun _ : Fin n => (0 : Rational))
  | 0 => rfl
  | k + 1 => by
      change (0 : Rational) = 0 + finSumRat (fun _ : Fin k => (0 : Rational))
      rw [← finSumRat_zero_eq k]; ring1

private theorem finSumRat_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Rational),
    finSumRat (fun i => finSumRat (fun j => f i j)) =
      finSumRat (fun j => finSumRat (fun i => f i j))
  | 0, n, _ => finSumRat_zero_eq n
  | m + 1, n, f => by
      change finSumRat (fun j => f 0 j) + finSumRat (fun i : Fin m => finSumRat (fun j => f i.succ j)) =
        finSumRat (fun j => f 0 j + finSumRat (fun i : Fin m => f i.succ j))
      rw [finSumRat_comm (fun (i : Fin m) j => f i.succ j), finSumRat_add]

/-- **Uniform geometric agreement with classical FHS:**
for every torus link configuration `cfg : LinkConfig g` and every finite chart depth `n`,
the classical FHS Berry-curvature sum `(1 / (2 π_n)) ∑_□ Im log_n(h_□)` agrees with the
exact integer `discreteChern cfg` within `(g.nx * g.ny) * (95 / 4) * (1 / 2) ^ n`. -/
public theorem fhsSum_error_geometric {g : Grid} (cfg : LinkConfig g) (n : Nat) :
    Fraction.abs (fhsSum cfg n - ((discreteChern cfg : Int) : Rational)) ≤
      ((g.nx * g.ny : Nat) : Rational) * (95 / 4) * (1 / 2 : Rational) ^ n := by
  -- Step 1: Uniform per-plaquette geometric bound summed over the `g.nx × g.ny` torus grid.
  have hgrid :
      Fraction.abs (finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
        principalImLog (cfg.holonomy i j) n -
        (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
         principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
         2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))))) ≤
      ((g.nx * g.ny : Nat) : Rational) * ((285 / 2) * (1 / 2 : Rational) ^ n) := by
    have hrow : ∀ i : Fin g.nx,
        Fraction.abs (finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.holonomy i j) n -
          (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
           principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
           2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)))) ≤
        (g.ny : Rational) * ((285 / 2) * (1 / 2 : Rational) ^ n) := fun i =>
      finSumRat_abs_le_const _ _ fun j =>
        plaquette_imLog_geometric (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j)
          (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))
          (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j)) n
    exact (finSumRat_abs_le_const _ _ hrow).trans_eq (by rw [Fraction.Cast.natCast_mul_direct]; ring1)
  -- Step 2: By periodic Stokes edge pairing + `principalImLog_conj_exact`, the RHS sum is EXACTLY
  -- `2 * piApprox n * discreteChern cfg`!
  have hstokes :
      gridSumRat g (fun i j =>
        principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
        principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
        2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
      2 * piApprox n * ((discreteChern cfg : Int) : Rational) := by
    unfold gridSumRat
    have hsplit1 :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
          principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i (g.nextY j))) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY (g.nextX i) j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkY i j)) n)) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) := by
      have hrow_split : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny =>
            principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
            principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
            2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i (g.nextY j))) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY (g.nextX i) j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n) -
          finSumRat (fun j : Fin g.ny => 2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) := by
        intro i
        rw [finSumRat_sub, finSumRat_add, finSumRat_add, finSumRat_add]
        ring1
      rw [finSumRat_congr hrow_split, finSumRat_sub, finSumRat_add, finSumRat_add, finSumRat_add]
    rw [hsplit1]
    have hshiftY :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i (g.nextY j))) n)) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i j)) n)) := by
      apply finSumRat_congr; intro i
      exact finSumRat_shift g.hy (fun j => principalImLog (conj (cfg.linkX i j)) n)
    have hshiftX :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY (g.nextX i) j) n)) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY i j) n)) := by
      rw [finSumRat_comm]
      have hinner : ∀ j : Fin g.ny,
          finSumRat (fun i : Fin g.nx => principalImLog (cfg.linkY (g.nextX i) j) n) =
          finSumRat (fun i : Fin g.nx => principalImLog (cfg.linkY i j) n) :=
        fun j => finSumRat_shift g.hx (fun i => principalImLog (cfg.linkY i j) n)
      rw [finSumRat_congr hinner, ← finSumRat_comm]
    rw [hshiftY, hshiftX]
    have hpairX :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i j)) n)) =
        2 * piApprox n * ((g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) : Int) : Rational) := by
      rw [← finSumRat_add]
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) : Int) : Rational) := by
        intro i
        rw [← finSumRat_add,
          finSumRat_congr (fun j => principalImLog_conj_exact (cfg.linkX i j) n),
          finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hpairY :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkY i j)) n)) =
        2 * piApprox n * ((g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) : Int) : Rational) := by
      rw [← finSumRat_add]
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) : Int) : Rational) := by
        intro i
        rw [← finSumRat_add,
          finSumRat_congr (fun j => principalImLog_conj_exact (cfg.linkY i j) n),
          finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hplaq :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        2 * piApprox n * ((g.gridSumInt (fun i j => plaquetteInt cfg i j) : Int) : Rational) := by
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => 2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny => plaquetteInt cfg i j) : Int) : Rational) := by
        intro i
        rw [finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hregrp :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n)) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        (finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n)) +
         finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n))) +
        (finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n)) +
         finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n))) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) := by ring1
    rw [hregrp, hpairX, hpairY, hplaq]
    unfold discreteChern
    rw [Grid.gridSumInt_add, Purelib.Algebra.Ring.IntCast.sub, Fraction.Cast.intCast_add_direct]
    have hcx : g.gridSumInt (fun i j => rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j))) =
        g.gridSumInt (fun i j => rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) := rfl
    have hcy : g.gridSumInt (fun i j => rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
        g.gridSumInt (fun i j => rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) := rfl
    rw [hcx, hcy]
    ring1
  -- Step 3: Divide by `2 * piApprox n ≥ 6 > 0`.
  have h2pi_ge6 : (6 : Rational) ≤ 2 * piApprox n :=
    (by decide +kernel : (6 : Rational) ≤ 2 * 3).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (piApprox_bounds n).1 (by decide))
  have h2pi_pos : (0 : Rational) < 2 * piApprox n := (by decide +kernel : (0 : Rational) < 6).trans_le h2pi_ge6
  have hdiff_eq : fhsSum cfg n - ((discreteChern cfg : Int) : Rational) =
      (1 / (2 * piApprox n)) *
        (gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
         2 * piApprox n * ((discreteChern cfg : Int) : Rational)) := by
    unfold fhsSum
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hc := Fraction.Field.mul_inv_cancel (2 * piApprox n) h2pi_pos.ne'
    calc
      1 * (2 * piApprox n)⁻¹ * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
          ((discreteChern cfg : Int) : Rational)
          = 1 * (2 * piApprox n)⁻¹ * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
            ((2 * piApprox n) * (2 * piApprox n)⁻¹) * ((discreteChern cfg : Int) : Rational) := by
              rw [hc]; ring1
      _ = 1 * (2 * piApprox n)⁻¹ *
            (gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
             2 * piApprox n * ((discreteChern cfg : Int) : Rational)) := by ring1
  rw [hdiff_eq, abs_mul_direct, abs_of_nonnegative (Field.div_nonneg_direct (by decide +kernel) h2pi_pos.le),
    ← hstokes]
  have hgrid_sub :
      gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
      gridSumRat g (fun i j =>
        principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
        principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
        2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
      finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
        principalImLog (cfg.holonomy i j) n -
        (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
         principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
         2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)))) := by
    unfold gridSumRat
    rw [← finSumRat_sub]
    apply finSumRat_congr; intro i
    rw [← finSumRat_sub]
  rw [hgrid_sub]
  have hinv_le : 1 / (2 * piApprox n) ≤ 1 / 6 :=
    Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) h2pi_ge6
  exact (Arithmetic.mul_le_mul_direct hinv_le hgrid (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel)).trans_eq (by
    calc (1 / 6 : Rational) * (((g.nx * g.ny : Nat) : Rational) * ((285 / 2) * (1 / 2 : Rational) ^ n))
        = ((g.nx * g.ny : Nat) : Rational) * ((1 / 6 : Rational) * (285 / 2)) * (1 / 2 : Rational) ^ n := by ring1
      _ = ((g.nx * g.ny : Nat) : Rational) * (95 / 4) * (1 / 2 : Rational) ^ n := by
          rw [show (1 / 6 : Rational) * (285 / 2) = 95 / 4 by decide +kernel])

/-- **Agreement with classical FHS:**
for every torus link configuration `cfg : LinkConfig g` and every requested rational accuracy
`ε > 0`, there is an explicit `N₀` such that for all `n ≥ N₀`, the classical FHS Berry-curvature
sum `(1 / (2 π_n)) ∑_□ Im log_n(h_□)` agrees with the purely rational integer
`discreteChern cfg` within `< ε`. -/
public theorem discreteChern_eq_fhsSum {g : Grid} (cfg : LinkConfig g)
    (eps : Rational) (heps : 0 < eps) :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      Fraction.abs (fhsSum cfg n - ((discreteChern cfg : Int) : Rational)) < eps := by
  let C : Rational := ((g.nx * g.ny : Nat) : Rational) * (95 / 8)
  let threshold := (Rounding.Floor.floor (C / eps)).toNat + 1
  refine ⟨threshold, Nat.succ_pos _, fun n hn => ?_⟩
  have hnPos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn
  have hPos := Fraction.Cast.Order.natCast_pos_direct hnPos
  have hRate : ((g.nx * g.ny : Nat) : Rational) * (95 / 4) * (1 / 2 : Rational) ^ n ≤ C / (n : Rational) := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (n : Rational)) _ hPos
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ hPos.ne']
    have hNonneg : (0 : Rational) ≤ ((g.nx * g.ny : Nat) : Rational) * (95 / 4) :=
      Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (by decide +kernel)
    exact (show ((g.nx * g.ny : Nat) : Rational) * (95 / 4) * (1 / 2 : Rational) ^ n * (n : Rational) =
        (((g.nx * g.ny : Nat) : Rational) * (95 / 4)) * ((n : Rational) * (1 / 2 : Rational) ^ n) by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (PrincipalLogarithm.nat_mul_half_pow_le_half n) hNonneg).trans_eq
        (by
          dsimp only [C]
          calc ((g.nx * g.ny : Nat) : Rational) * (95 / 4) * (1 / 2)
              = ((g.nx * g.ny : Nat) : Rational) * ((95 / 4 : Rational) * (1 / 2)) := by ring1
            _ = ((g.nx * g.ny : Nat) : Rational) * (95 / 8) := by
                rw [show (95 / 4 : Rational) * (1 / 2) = 95 / 8 by decide +kernel]))
  exact ((fhsSum_error_geometric cfg n).trans hRate).trans_lt
    ((Rounding.Floor.Bounds.div_natCast_lt_iff heps hnPos).mpr hn)

/-- At any stage, an integer equals the discrete Chern number if their two absolute errors against
the FHS sum add to less than one, the spacing of distinct integers. -/
public theorem discreteChern_unique_of_fhs {g : Grid} (cfg : LinkConfig g) (k : Int) (n : Nat)
    (gap : Fraction.abs (fhsSum cfg n - (discreteChern cfg : Rational)) +
      Fraction.abs (fhsSum cfg n - (k : Rational)) < 1) : k = discreteChern cfg := by
  let d := discreteChern cfg - k
  have triangle := rat_abs_sub_triangle (discreteChern cfg : Rational) (fhsSum cfg n) (k : Rational)
  rw [abs_sub_comm_direct (discreteChern cfg : Rational) (fhsSum cfg n), ← Purelib.Algebra.Ring.IntCast.sub] at triangle
  have small : Fraction.abs (d : Rational) < 1 := triangle.trans_lt gap
  have upper : (d : Rational) < 1 := (Basic.le_max_left _ _).trans_lt small
  have lower : - (d : Rational) < 1 := (Basic.le_max_right _ _).trans_lt small
  rw [← Purelib.Algebra.Ring.IntCast.neg] at lower
  have below := (Fraction.Cast.Order.intCast_lt_intCast_iff_direct d 1).mp upper
  have above := (Fraction.Cast.Order.intCast_lt_intCast_iff_direct (-d) 1).mp lower
  dsimp only [d] at below above
  omega0

end Purelib.Topology.Chern.Analytic.LogarithmBridge
