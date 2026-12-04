module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational discrete Chern number on a periodic torus grid

Defines the integer cocycle Chern number
`discreteChern cfg = ∑_e w(u_e, conj u_e) - ∑_□ n_□ ∈ ℤ`
on any `LinkConfig`, and proves:
- exact gauge invariance (`chern_gauge_invariant`) for arbitrary non-unit rational gauges;
- exact perturbation invariance (`chern_perturbation_invariant`) inside the rational sector
  `Re δ > 0 ∧ 3 |Im δ| ≤ Re δ` whenever coarse plaquette holonomies satisfy `Re h_□ > 0`;
- exact subdivision formulas and invariance (`chern_splitLastRow_diff`,
  `chern_splitLastRow_invariant`, `chern_splitLastCol_invariant`);
- exact orientation-reversal identity (`chern_transpose_add`, `chern_orientation_neg`).
-/

namespace Purelib.Topology.Chern.DiscreteChern

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid

public section

/-- Oriented CCW plaquette cocycle integer `n_□(i, j)` for plaquette `(i, j)`. -/
@[expose] def plaquetteInt {g : Grid} (cfg : LinkConfig g)
    (i : Fin g.nx) (j : Fin g.ny) : Int :=
  plaquetteCocycle
    (cfg.linkX i j) (cfg.linkY (g.nextX i) j)
    (Canonical.conj (cfg.linkX i (g.nextY j))) (Canonical.conj (cfg.linkY i j))

/-- Purely rational integer cocycle Chern number on a closed periodic torus grid:
`C(u) = ∑_{e} w(u_e, conj u_e) - ∑_□ n_□ ∈ ℤ`. -/
@[expose] def discreteChern {g : Grid} (cfg : LinkConfig g) : Int :=
  g.gridSumInt (fun i j =>
    rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
    rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) -
  g.gridSumInt (fun i j => plaquetteInt cfg i j)

/-! ## Exact gauge invariance (arbitrary non-unit rational gauges) -/

/-- Exact gauge invariance: multiplying every edge link by `conj λ_p * u_{p → q} * λ_q`
for any nonzero rational vertex gauge `lam` leaves `discreteChern` strictly unchanged. -/
theorem chern_gauge_invariant {g : Grid} (cfg : LinkConfig g)
    (lam : Fin g.nx → Fin g.ny → Canonical) (hlam : ∀ i j, lam i j ≠ 0) :
    discreteChern (cfg.gaugeTransform lam hlam) = discreteChern cfg := by
  let lamCut := fun i j => rayCocycle (lam i j) (Canonical.conj (lam i j))
  let cfg' := cfg.gaugeTransform lam hlam
  -- Edgewise gauge identity for any link `u` from `l₀` to `l₁`:
  have hedge : ∀ {u l₀ l₁ : Canonical}, u ≠ 0 → l₀ ≠ 0 → l₁ ≠ 0 →
      rayCocycle (Canonical.conj l₀ * u * l₁) (Canonical.conj (Canonical.conj l₀ * u * l₁)) -
        rayCocycle u (Canonical.conj u) =
        rayCocycle l₀ (Canonical.conj l₀) + rayCocycle l₁ (Canonical.conj l₁) -
          (rayCocycle (Canonical.conj l₀) u + rayCocycle (Canonical.conj l₀ * u) l₁) -
          (rayCocycle (Canonical.conj l₁) (Canonical.conj u) +
            rayCocycle (Canonical.conj l₁ * Canonical.conj u) l₀) := by
    intro u l₀ l₁ hu hl₀ hl₁
    have hconj : Canonical.conj (Canonical.conj l₀ * u * l₁) =
        Canonical.conj l₁ * Canonical.conj u * l₀ := by
      rw [Canonical.conj_mul, Canonical.conj_mul, Canonical.conj_conj]; ring0
    rw [hconj]
    have gm := rayCocycle_gauge_mul hu (Canonical.conj_ne_zero hu) hl₀ hl₁ hl₀
    have huu : u * Canonical.conj u ≠ 0 := by
      intro h0
      have h1 := congrArg (u⁻¹ * ·) h0
      have hL : u⁻¹ * (u * Canonical.conj u) = (u⁻¹ * u) * Canonical.conj u := by ring0
      have hR : u⁻¹ * (0 : Canonical) = 0 := by ring0
      rw [hL, hR, Canonical.inv_mul_cancel u hu] at h1
      have h1c : (1 : Canonical) * Canonical.conj u = Canonical.conj u := by ring0
      rw [h1c] at h1
      exact Canonical.conj_ne_zero hu h1
    have gs := gauge_shift_self huu hl₀
    dsimp only at gm ⊢
    omega0
  -- Generalize `Δ` as an opaque function so `gridSumInt_add` does not unfold its inner `+`:
  generalize hΔdef :
    (fun (u ls le : Canonical) =>
      rayCocycle (Canonical.conj ls) u + rayCocycle (Canonical.conj ls * u) le) = Δ
  have hedgeD : ∀ {u l₀ l₁ : Canonical}, u ≠ 0 → l₀ ≠ 0 → l₁ ≠ 0 →
      rayCocycle (Canonical.conj l₀ * u * l₁) (Canonical.conj (Canonical.conj l₀ * u * l₁)) -
        rayCocycle u (Canonical.conj u) =
        rayCocycle l₀ (Canonical.conj l₀) + rayCocycle l₁ (Canonical.conj l₁) -
          Δ u l₀ l₁ - Δ (Canonical.conj u) l₁ l₀ := by
    intro u l₀ l₁ hu hl₀ hl₁
    rw [← hΔdef]
    exact hedge hu hl₀ hl₁
  -- Sum edge differences over the torus:
  have hEdgeDiff :
      g.gridSumInt (fun i j =>
          rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
          rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
        g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
          rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
      g.gridSumInt (fun i j =>
        lamCut i j + lamCut (g.nextX i) j + lamCut i j + lamCut i (g.nextY j) -
        (Δ (cfg.linkX i j) (lam i j) (lam (g.nextX i) j) +
         Δ (Canonical.conj (cfg.linkX i j)) (lam (g.nextX i) j) (lam i j) +
         Δ (cfg.linkY i j) (lam i j) (lam i (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkY i j)) (lam i (g.nextY j)) (lam i j))) := by
    rw [← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hx := hedgeD (cfg.linkX_ne_zero i j) (hlam i j) (hlam (g.nextX i) j)
    have hy := hedgeD (cfg.linkY_ne_zero i j) (hlam i j) (hlam i (g.nextY j))
    change (rayCocycle (Canonical.conj (lam i j) * cfg.linkX i j * lam (g.nextX i) j)
          (Canonical.conj (Canonical.conj (lam i j) * cfg.linkX i j * lam (g.nextX i) j)) +
        rayCocycle (Canonical.conj (lam i j) * cfg.linkY i j * lam i (g.nextY j))
          (Canonical.conj (Canonical.conj (lam i j) * cfg.linkY i j * lam i (g.nextY j)))) -
        (rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
         rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) = _
    dsimp only [lamCut]
    omega0
  -- Sum plaquette differences over the torus:
  have hPlaqDiff :
      g.gridSumInt (fun i j => plaquetteInt cfg' i j) -
        g.gridSumInt (fun i j => plaquetteInt cfg i j) =
      g.gridSumInt (fun i j =>
        lamCut i j + lamCut (g.nextX i) j + lamCut (g.nextX i) (g.nextY j) + lamCut i (g.nextY j) -
        (Δ (cfg.linkX i j) (lam i j) (lam (g.nextX i) j) +
         Δ (cfg.linkY (g.nextX i) j) (lam (g.nextX i) j) (lam (g.nextX i) (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkX i (g.nextY j))) (lam (g.nextX i) (g.nextY j)) (lam i (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkY i j)) (lam i (g.nextY j)) (lam i j))) := by
    rw [← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hp := plaquetteCocycle_gauge
      (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))
      (hlam i j) (hlam (g.nextX i) j) (hlam (g.nextX i) (g.nextY j)) (hlam i (g.nextY j))
    have hc3 : Canonical.conj (cfg'.linkX i (g.nextY j)) =
        Canonical.conj (lam (g.nextX i) (g.nextY j)) *
          Canonical.conj (cfg.linkX i (g.nextY j)) * lam i (g.nextY j) := by
      change Canonical.conj (Canonical.conj (lam i (g.nextY j)) * cfg.linkX i (g.nextY j) *
        lam (g.nextX i) (g.nextY j)) = _
      rw [Canonical.conj_mul, Canonical.conj_mul, Canonical.conj_conj]; ring0
    have hc4 : Canonical.conj (cfg'.linkY i j) =
        Canonical.conj (lam i (g.nextY j)) * Canonical.conj (cfg.linkY i j) * lam i j := by
      change Canonical.conj (Canonical.conj (lam i j) * cfg.linkY i j * lam i (g.nextY j)) = _
      rw [Canonical.conj_mul, Canonical.conj_mul, Canonical.conj_conj]; ring0
    unfold plaquetteInt
    change plaquetteCocycle (Canonical.conj (lam i j) * cfg.linkX i j * lam (g.nextX i) j)
        (Canonical.conj (lam (g.nextX i) j) * cfg.linkY (g.nextX i) j *
          lam (g.nextX i) (g.nextY j))
        (Canonical.conj (cfg'.linkX i (g.nextY j)))
        (Canonical.conj (cfg'.linkY i j)) - _ = _
    rw [hc3, hc4]
    rw [← hΔdef]
    exact hp
  -- Exact Stokes/cyclic-shift cancellation of all `lamCut` and `Δ` terms!
  have hsLamX := g.gridSumInt_shiftX lamCut
  have hsLamY := g.gridSumInt_shiftY lamCut
  have hsLamXY : g.gridSumInt (fun i j => lamCut (g.nextX i) (g.nextY j)) = g.gridSumInt lamCut := by
    rw [g.gridSumInt_shiftX (fun i j => lamCut i (g.nextY j)), hsLamY]
  have hsDX := g.gridSumInt_shiftY (fun i j =>
    Δ (Canonical.conj (cfg.linkX i j)) (lam (g.nextX i) j) (lam i j))
  have hsDY := g.gridSumInt_shiftX (fun i j =>
    Δ (cfg.linkY i j) (lam i j) (lam i (g.nextY j)))
  -- Expand both sums using `gridSumInt_add`/`gridSumInt_sub`:
  have hEdgeEq :
      g.gridSumInt (fun i j =>
        lamCut i j + lamCut (g.nextX i) j + lamCut i j + lamCut i (g.nextY j) -
        (Δ (cfg.linkX i j) (lam i j) (lam (g.nextX i) j) +
         Δ (Canonical.conj (cfg.linkX i j)) (lam (g.nextX i) j) (lam i j) +
         Δ (cfg.linkY i j) (lam i j) (lam i (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkY i j)) (lam i (g.nextY j)) (lam i j))) =
      g.gridSumInt (fun i j =>
        lamCut i j + lamCut (g.nextX i) j + lamCut (g.nextX i) (g.nextY j) + lamCut i (g.nextY j) -
        (Δ (cfg.linkX i j) (lam i j) (lam (g.nextX i) j) +
         Δ (cfg.linkY (g.nextX i) j) (lam (g.nextX i) j) (lam (g.nextX i) (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkX i (g.nextY j))) (lam (g.nextX i) (g.nextY j)) (lam i (g.nextY j)) +
         Δ (Canonical.conj (cfg.linkY i j)) (lam i (g.nextY j)) (lam i j))) := by
    rw [g.gridSumInt_sub, g.gridSumInt_sub,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add]
    rw [hsLamX, hsLamY, hsLamXY, hsDX, hsDY]
    ring0
  unfold discreteChern
  change (g.gridSumInt (fun i j =>
      rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
      rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
    g.gridSumInt (fun i j => plaquetteInt cfg' i j)) = _
  omega0

/-! ## Exact perturbation invariance in the small rational sector -/

/-- If every edge perturbation `dX i j`, `dY i j` lies in the small rational sector
`Re δ > 0 ∧ 3 |Im δ| ≤ Re δ` and every unperturbed plaquette holonomy satisfies
`0 < (cfg.holonomy i j).re`, then `discreteChern` is strictly invariant. -/
theorem chern_perturbation_invariant {g : Grid} (cfg : LinkConfig g)
    (dX dY : Fin g.nx → Fin g.ny → Canonical)
    (hdX : ∀ i j, InSmallSector (dX i j)) (hdY : ∀ i j, InSmallSector (dY i j))
    (hHol : ∀ i j, 0 < (cfg.holonomy i j).re) :
    discreteChern (cfg.perturb dX dY (fun i j => inSmallSector_ne_zero (hdX i j))
      (fun i j => inSmallSector_ne_zero (hdY i j))) = discreteChern cfg := by
  let hdXnz : ∀ i j, dX i j ≠ 0 := fun i j => inSmallSector_ne_zero (hdX i j)
  let hdYnz : ∀ i j, dY i j ≠ 0 := fun i j => inSmallSector_ne_zero (hdY i j)
  let cfg' := cfg.perturb dX dY hdXnz hdYnz
  -- Edgewise perturbation identity: `w(u δ, conj(u δ)) - w(u, conj u) = -w(u, δ) - w(conj u, conj δ)`
  have hedge : ∀ {u d : Canonical}, u ≠ 0 → InSmallSector d →
      rayCocycle (u * d) (Canonical.conj (u * d)) - rayCocycle u (Canonical.conj u) =
        -(rayCocycle u d + rayCocycle (Canonical.conj u) (Canonical.conj d)) := by
    intro u d hu hd
    have hdnz := inSmallSector_ne_zero hd
    have hcd := inSmallSector_conj hd
    have h1 := rayCocycle_add_conj hu hdnz
    have h2 : rayCocycle d (Canonical.conj d) = 0 :=
      rayCocycle_rightHalfPlane_zero hd.1 hcd.1
    omega0
  have hEdgeDiff :
      g.gridSumInt (fun i j =>
          rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
          rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
        g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
          rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg.linkX i j) (dX i j) +
          rayCocycle (Canonical.conj (cfg.linkX i j)) (Canonical.conj (dX i j)) +
          rayCocycle (cfg.linkY i j) (dY i j) +
          rayCocycle (Canonical.conj (cfg.linkY i j)) (Canonical.conj (dY i j)))) := by
    rw [← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hx := hedge (cfg.linkX_ne_zero i j) (hdX i j)
    have hy := hedge (cfg.linkY_ne_zero i j) (hdY i j)
    change (rayCocycle (cfg.linkX i j * dX i j) (Canonical.conj (cfg.linkX i j * dX i j)) +
        rayCocycle (cfg.linkY i j * dY i j) (Canonical.conj (cfg.linkY i j * dY i j))) -
        (rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
         rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) = _
    omega0
  have hPlaqDiff :
      g.gridSumInt (fun i j => plaquetteInt cfg' i j) -
        g.gridSumInt (fun i j => plaquetteInt cfg i j) =
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg.linkX i j) (dX i j) +
          rayCocycle (cfg.linkY (g.nextX i) j) (dY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg.linkX i (g.nextY j)))
            (Canonical.conj (dX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg.linkY i j)) (Canonical.conj (dY i j)))) := by
    rw [← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hsec := rayCocycle_sector_quadruple
      (hdX i j) (hdY (g.nextX i) j)
      (inSmallSector_conj (hdX i (g.nextY j))) (inSmallSector_conj (hdY i j))
    have hp := plaquetteCocycle_mul_perturbation
      (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))
      (hdXnz i j) (hdYnz (g.nextX i) j)
      (Canonical.conj_ne_zero (hdXnz i (g.nextY j)))
      (Canonical.conj_ne_zero (hdYnz i j))
    have hhol0 : rayCocycle (cfg.holonomy i j)
        (dX i j * dY (g.nextX i) j * Canonical.conj (dX i (g.nextY j)) *
          Canonical.conj (dY i j)) = 0 :=
      rayCocycle_rightHalfPlane_zero (hHol i j) hsec.2.2.1
    unfold plaquetteInt
    change plaquetteCocycle (cfg.linkX i j * dX i j) (cfg.linkY (g.nextX i) j * dY (g.nextX i) j)
        (Canonical.conj (cfg.linkX i (g.nextY j) * dX i (g.nextY j)))
        (Canonical.conj (cfg.linkY i j * dY i j)) - _ = _
    rw [Canonical.conj_mul, Canonical.conj_mul]
    rw [hp, hsec.2.2.2]
    change (0 : Int) + rayCocycle (cfg.holonomy i j) _ - _ = _
    rw [hhol0]; ring0
  -- Cyclic-shift cancellation matches `hEdgeDiff` and `hPlaqDiff` identically!
  have hsX := g.gridSumInt_shiftY (fun i j =>
    rayCocycle (Canonical.conj (cfg.linkX i j)) (Canonical.conj (dX i j)))
  have hsY := g.gridSumInt_shiftX (fun i j => rayCocycle (cfg.linkY i j) (dY i j))
  have hCancel :
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg.linkX i j) (dX i j) +
          rayCocycle (Canonical.conj (cfg.linkX i j)) (Canonical.conj (dX i j)) +
          rayCocycle (cfg.linkY i j) (dY i j) +
          rayCocycle (Canonical.conj (cfg.linkY i j)) (Canonical.conj (dY i j)))) =
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg.linkX i j) (dX i j) +
          rayCocycle (cfg.linkY (g.nextX i) j) (dY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg.linkX i (g.nextY j)))
            (Canonical.conj (dX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg.linkY i j)) (Canonical.conj (dY i j)))) := by
    have hneg : ∀ f : Fin g.nx → Fin g.ny → Int,
        g.gridSumInt (fun i j => -f i j) = -g.gridSumInt f := fun f => by
      unfold Grid.gridSumInt
      rw [finSumInt_congr (fun i => finSumInt_neg (f i)), finSumInt_neg]
    rw [hneg, hneg]
    congr 1
    rw [g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add, hsX, hsY]
    ring0
  unfold discreteChern
  change (g.gridSumInt (fun i j =>
      rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
      rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
    g.gridSumInt (fun i j => plaquetteInt cfg' i j)) = _
  omega0

/-! ## Exact orientation-reversal identity -/

/-- Exact transposition identity: swapping `x` and `y` axes gives
`discreteChern cfg.transpose + discreteChern cfg = ∑_□ w(h_□, conj h_□)`. -/
theorem chern_transpose_add {g : Grid} (cfg : LinkConfig g) :
    discreteChern cfg.transpose + discreteChern cfg =
      g.gridSumInt (fun i j => rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j))) := by
  have hEdgeT :
      g.transpose.gridSumInt (fun j i =>
          rayCocycle (cfg.transpose.linkX j i) (Canonical.conj (cfg.transpose.linkX j i)) +
          rayCocycle (cfg.transpose.linkY j i) (Canonical.conj (cfg.transpose.linkY j i))) =
        g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
          rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) := by
    change g.transpose.gridSumInt (fun j i =>
        rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)) +
        rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j))) = _
    rw [g.gridSumInt_transpose (fun i j =>
      rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)) +
      rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)))]
    apply g.gridSumInt_congr
    intro i j; ring0
  have hPlaqT :
      g.transpose.gridSumInt (fun j i => plaquetteInt cfg.transpose j i) =
        g.gridSumInt (fun i j =>
          plaquetteCocycle (cfg.linkY i j) (cfg.linkX i (g.nextY j))
            (Canonical.conj (cfg.linkY (g.nextX i) j)) (Canonical.conj (cfg.linkX i j))) :=
    g.gridSumInt_transpose (fun i j =>
      plaquetteCocycle (cfg.linkY i j) (cfg.linkX i (g.nextY j))
        (Canonical.conj (cfg.linkY (g.nextX i) j)) (Canonical.conj (cfg.linkX i j)))
  have hPlaqSum :
      g.gridSumInt (fun i j => plaquetteInt cfg i j) +
        g.transpose.gridSumInt (fun j i => plaquetteInt cfg.transpose j i) =
      g.gridSumInt (fun i j =>
        rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
        rayCocycle (cfg.linkY (g.nextX i) j) (Canonical.conj (cfg.linkY (g.nextX i) j)) +
        rayCocycle (cfg.linkX i (g.nextY j)) (Canonical.conj (cfg.linkX i (g.nextY j))) +
        rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)) -
        rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j))) := by
    rw [hPlaqT, ← g.gridSumInt_add]
    apply g.gridSumInt_congr
    intro i j
    have hrev := plaquetteCocycle_add_reverse_conj
      (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))
    rw [Canonical.conj_conj, Canonical.conj_conj] at hrev
    have hc3 : rayCocycle (Canonical.conj (cfg.linkX i (g.nextY j))) (cfg.linkX i (g.nextY j)) =
        rayCocycle (cfg.linkX i (g.nextY j)) (Canonical.conj (cfg.linkX i (g.nextY j))) :=
      rayCocycle_comm _ _
    have hc4 : rayCocycle (Canonical.conj (cfg.linkY i j)) (cfg.linkY i j) =
        rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)) :=
      rayCocycle_comm _ _
    rw [hc3, hc4] at hrev
    exact hrev
  have hsX := g.gridSumInt_shiftY (fun i j =>
    rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)))
  have hsY := g.gridSumInt_shiftX (fun i j =>
    rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)))
  rw [g.gridSumInt_sub, g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add, hsX, hsY] at hPlaqSum
  unfold discreteChern
  rw [hEdgeT]
  rw [g.gridSumInt_add] at *
  omega0

/-- Reversing torus orientation negates `discreteChern` whenever every plaquette holonomy
avoids the negative real branch cut `(-∞, 0)` (in particular whenever `0 < (holonomy i j).re`). -/
theorem chern_orientation_neg {g : Grid} (cfg : LinkConfig g)
    (hCut : ∀ i j, ¬((cfg.holonomy i j).im = 0 ∧ (cfg.holonomy i j).re < 0)) :
    discreteChern cfg.transpose = -discreteChern cfg := by
  have h := chern_transpose_add cfg
  have h0 : g.gridSumInt (fun i j =>
      rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j))) = 0 := by
    have hpt : ∀ i j, rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j)) = 0 := by
      intro i j
      rw [rayCocycle_conj (cfg.holonomy_ne_zero i j), ite_eq_right (hCut i j)]
    rw [g.gridSumInt_congr hpt]
    unfold Grid.gridSumInt
    rw [finSumInt_congr (fun _ => finSumInt_zero), finSumInt_zero]
  rw [h0] at h
  omega0

/-! ## Exact subdivision formula and refinement invariance -/

/-- Exact row-subdivision Chern difference: splitting the last row (`j = ny - 1`) into two
sub-rows along interior links `vX` with `aY i * bY i = linkY i (ny - 1)` shifts `discreteChern`
by exactly `∑_i w(hBot i, hTop i)`. -/
theorem chern_splitLastRow_diff {g : Grid} (cfg : LinkConfig g)
    (aY bY vX : Fin g.nx → Canonical)
    (haY : ∀ i, aY i ≠ 0) (hbY : ∀ i, bY i ≠ 0) (hvX : ∀ i, vX i ≠ 0)
    (hfac : ∀ i, aY i * bY i = cfg.linkY i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩) :
    let cfg' := cfg.splitLastRow aY bY vX haY hbY hvX
    let jLast : Fin g.ny := ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩
    let j0 : Fin g.ny := ⟨0, g.hy⟩
    let hBot := fun i => cfg.linkX i jLast * aY (g.nextX i) * Canonical.conj (vX i) * Canonical.conj (aY i)
    let hTop := fun i => vX i * bY (g.nextX i) * Canonical.conj (cfg.linkX i j0) * Canonical.conj (bY i)
    discreteChern cfg' - discreteChern cfg =
      finSumInt (fun i : Fin g.nx => rayCocycle (hBot i) (hTop i)) := by
  intro cfg' jLast j0 hBot hTop
  -- Helper: split `finSumInt` on `Fin (n + 1)` into `0..n-2` (`Fin (n - 1)`), `n - 1`, and `n`!
  -- Even cleaner: compare each column `i : Fin g.nx` directly via `finSumInt_snoc`!
  have hnyPos : g.ny = (g.ny - 1) + 1 := (Nat.sub_add_cancel g.hy).symm
  -- Rewrite column-wise using `finSumInt_snoc` TWICE on `g.ny + 1` and ONCE on `g.ny`!
  have hColEdge : ∀ i : Fin g.nx,
      finSumInt (fun j : Fin (g.ny + 1) =>
          rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
          rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
        finSumInt (fun j : Fin g.ny =>
          rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
          rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
      rayCocycle (vX i) (Canonical.conj (vX i)) +
        rayCocycle (aY i) (Canonical.conj (aY i)) +
        rayCocycle (bY i) (Canonical.conj (bY i)) -
        rayCocycle (cfg.linkY i jLast) (Canonical.conj (cfg.linkY i jLast)) := by
    intro i
    rw [finSumInt_snoc (fun j : Fin (g.ny + 1) => _)]
    -- Last entry `j = Fin.last g.ny` has `linkX = vX i`, `linkY = bY i`!
    have hLastX : cfg'.linkX i (Fin.last g.ny) = vX i := by
      change (if h : g.ny < g.ny then _ else vX i) = vX i
      rw [dite_eq_right (Nat.lt_irrefl g.ny)]
    have hLastY : cfg'.linkY i (Fin.last g.ny) = bY i := by
      change (if h1 : g.ny + 1 < g.ny then _ else if g.ny + 1 = g.ny then aY i else bY i) = bY i
      rw [dite_eq_right (by omega0), ite_eq_right (by omega0)]
    rw [hLastX, hLastY]
    -- On `j : Fin g.ny`, compare `cfg'` at `j.castSucc` against `cfg` at `j`:
    -- they agree for every `j ≠ jLast`, and at `j = jLast`, `cfg'.linkX = cfg.linkX`, `cfg'.linkY = aY i`!
    have hDiffFin :
        finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg'.linkX i j.castSucc) (Canonical.conj (cfg'.linkX i j.castSucc)) +
            rayCocycle (cfg'.linkY i j.castSucc) (Canonical.conj (cfg'.linkY i j.castSucc))) -
          finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
            rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
        rayCocycle (aY i) (Canonical.conj (aY i)) -
          rayCocycle (cfg.linkY i jLast) (Canonical.conj (cfg.linkY i jLast)) := by
      rw [← finSumInt_sub]
      -- Split `g.ny = m + 1` via `cases`!
      cases g with
      | mk nx ny hx hy =>
          cases ny with
          | zero => exact False.elim (Nat.lt_irrefl 0 hy)
          | succ m =>
              rw [finSumInt_snoc]
              have hpre : ∀ j : Fin m,
                  (rayCocycle (cfg'.linkX i j.castSucc.castSucc)
                      (Canonical.conj (cfg'.linkX i j.castSucc.castSucc)) +
                    rayCocycle (cfg'.linkY i j.castSucc.castSucc)
                      (Canonical.conj (cfg'.linkY i j.castSucc.castSucc))) -
                  (rayCocycle (cfg.linkX i j.castSucc) (Canonical.conj (cfg.linkX i j.castSucc)) +
                    rayCocycle (cfg.linkY i j.castSucc) (Canonical.conj (cfg.linkY i j.castSucc))) = 0 := by
                intro j
                have hX : cfg'.linkX i j.castSucc.castSucc = cfg.linkX i j.castSucc := by
                  change (if h : j.val < m + 1 then cfg.linkX i ⟨j.val, h⟩ else vX i) = _
                  rw [dite_eq_left (Nat.lt_succ_of_lt j.isLt)]; rfl
                have hY : cfg'.linkY i j.castSucc.castSucc = cfg.linkY i j.castSucc := by
                  change (if h1 : j.val + 1 < m + 1 then cfg.linkY i ⟨j.val, _⟩ else _) = _
                  rw [dite_eq_left (Nat.succ_lt_succ j.isLt)]; rfl
                rw [hX, hY]; ring0
              rw [finSumInt_congr hpre, finSumInt_zero]
              have hLX : cfg'.linkX i (Fin.last m).castSucc = cfg.linkX i (Fin.last m) := by
                change (if h : m < m + 1 then cfg.linkX i ⟨m, h⟩ else vX i) = _
                rw [dite_eq_left (Nat.lt_succ_self m)]; rfl
              have hLY : cfg'.linkY i (Fin.last m).castSucc = aY i := by
                change (if h1 : m + 1 < m + 1 then _ else if m + 1 = m + 1 then aY i else bY i) = aY i
                rw [dite_eq_right (Nat.lt_irrefl (m + 1)), ite_eq_left rfl]
              have hjLast : jLast = Fin.last m := Fin.ext (by change (m + 1) - 1 = m; omega0)
              rw [hLX, hLY, hjLast]; ring0
    omega0
  have hColPlaq : ∀ i : Fin g.nx,
      finSumInt (fun j : Fin (g.ny + 1) => plaquetteInt cfg' i j) -
        finSumInt (fun j : Fin g.ny => plaquetteInt cfg i j) =
      plaquetteCocycle (cfg.linkX i jLast) (aY (g.nextX i)) (Canonical.conj (vX i)) (Canonical.conj (aY i)) +
        plaquetteCocycle (vX i) (bY (g.nextX i)) (Canonical.conj (cfg.linkX i j0)) (Canonical.conj (bY i)) -
        plaquetteInt cfg i jLast := by
    intro i
    rw [finSumInt_snoc (fun j : Fin (g.ny + 1) => plaquetteInt cfg' i j)]
    have hTopPlaq : plaquetteInt cfg' i (Fin.last g.ny) =
        plaquetteCocycle (vX i) (bY (g.nextX i))
          (Canonical.conj (cfg.linkX i j0)) (Canonical.conj (bY i)) := by
      unfold plaquetteInt
      have h1 : cfg'.linkX i (Fin.last g.ny) = vX i := by
        change (if h : g.ny < g.ny then _ else vX i) = vX i
        rw [dite_eq_right (Nat.lt_irrefl g.ny)]
      have h2 : cfg'.linkY (g.splitY.nextX i) (Fin.last g.ny) = bY (g.nextX i) := by
        change (if h1 : g.ny + 1 < g.ny then _ else if g.ny + 1 = g.ny then _ else bY (g.nextX i)) = _
        rw [dite_eq_right (by omega0), ite_eq_right (by omega0)]
      have hnext : g.splitY.nextY (Fin.last g.ny) = ⟨0, Nat.zero_lt_succ g.ny⟩ := by
        apply Fin.ext; change (g.ny + 1) % (g.ny + 1) = 0; exact Nat.mod_self (g.ny + 1)
      have h3 : cfg'.linkX i (g.splitY.nextY (Fin.last g.ny)) = cfg.linkX i j0 := by
        rw [hnext]
        change (if h : 0 < g.ny then cfg.linkX i ⟨0, h⟩ else vX i) = cfg.linkX i j0
        rw [dite_eq_left g.hy]
      have h4 : cfg'.linkY i (Fin.last g.ny) = bY i := by
        change (if h1 : g.ny + 1 < g.ny then _ else if g.ny + 1 = g.ny then _ else bY i) = bY i
        rw [dite_eq_right (by omega0), ite_eq_right (by omega0)]
      rw [h1, h2, h3, h4]
    rw [hTopPlaq]
    have hDiffFin :
        finSumInt (fun j : Fin g.ny => plaquetteInt cfg' i j.castSucc) -
          finSumInt (fun j : Fin g.ny => plaquetteInt cfg i j) =
        plaquetteCocycle (cfg.linkX i jLast) (aY (g.nextX i))
            (Canonical.conj (vX i)) (Canonical.conj (aY i)) -
          plaquetteInt cfg i jLast := by
      rw [← finSumInt_sub]
      cases g with
      | mk nx ny hx hy =>
          cases ny with
          | zero => exact False.elim (Nat.lt_irrefl 0 hy)
          | succ m =>
              rw [finSumInt_snoc]
              have hpre : ∀ j : Fin m,
                  plaquetteInt cfg' i j.castSucc.castSucc - plaquetteInt cfg i j.castSucc = 0 := by
                intro j
                have hX1 : cfg'.linkX i j.castSucc.castSucc = cfg.linkX i j.castSucc := by
                  change (if h : j.val < m + 1 then cfg.linkX i ⟨j.val, h⟩ else vX i) = _
                  rw [dite_eq_left (Nat.lt_succ_of_lt j.isLt)]; rfl
                have hY1 : cfg'.linkY (Grid.nextX _ i) j.castSucc.castSucc =
                    cfg.linkY (Grid.nextX _ i) j.castSucc := by
                  change (if h1 : j.val + 1 < m + 1 then cfg.linkY _ ⟨j.val, _⟩ else _) = _
                  rw [dite_eq_left (Nat.succ_lt_succ j.isLt)]; rfl
                have hY2 : cfg'.linkY i j.castSucc.castSucc = cfg.linkY i j.castSucc := by
                  change (if h1 : j.val + 1 < m + 1 then cfg.linkY i ⟨j.val, _⟩ else _) = _
                  rw [dite_eq_left (Nat.succ_lt_succ j.isLt)]; rfl
                have hnext1 : Grid.nextY (Grid.splitY ⟨nx, m + 1, hx, hy⟩)
                    j.castSucc.castSucc = ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ := by
                  apply Fin.ext; change (j.val + 1) % (m + 1 + 1) = j.val + 1
                  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt))
                have hnext2 : Grid.nextY ⟨nx, m + 1, hx, hy⟩ j.castSucc =
                    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
                  apply Fin.ext; change (j.val + 1) % (m + 1) = j.val + 1
                  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)
                have hX2 : cfg'.linkX i
                    (Grid.nextY (Grid.splitY ⟨nx, m + 1, hx, hy⟩) j.castSucc.castSucc) =
                    cfg.linkX i (Grid.nextY ⟨nx, m + 1, hx, hy⟩ j.castSucc) := by
                  rw [hnext1, hnext2]
                  change (if h : j.val + 1 < m + 1 then cfg.linkX i ⟨j.val + 1, h⟩ else vX i) = _
                  rw [dite_eq_left (Nat.succ_lt_succ j.isLt)]
                unfold plaquetteInt
                rw [hX1, hY1, hX2, hY2]; ring0
              rw [finSumInt_congr hpre, finSumInt_zero]
              have hX1 : cfg'.linkX i (Fin.last m).castSucc = cfg.linkX i (Fin.last m) := by
                change (if h : m < m + 1 then cfg.linkX i ⟨m, h⟩ else vX i) = _
                rw [dite_eq_left (Nat.lt_succ_self m)]; rfl
              have hY1 : cfg'.linkY (Grid.nextX (Grid.splitY ⟨nx, m + 1, hx, hy⟩) i) (Fin.last m).castSucc =
                  aY (Grid.nextX ⟨nx, m + 1, hx, hy⟩ i) := by
                change (if h1 : m + 1 < m + 1 then _ else if m + 1 = m + 1 then _ else _) = _
                rw [dite_eq_right (Nat.lt_irrefl (m + 1)), ite_eq_left rfl]; rfl
              have hY2 : cfg'.linkY i (Fin.last m).castSucc = aY i := by
                change (if h1 : m + 1 < m + 1 then _ else if m + 1 = m + 1 then aY i else bY i) = aY i
                rw [dite_eq_right (Nat.lt_irrefl (m + 1)), ite_eq_left rfl]
              have hnext : Grid.nextY (Grid.splitY ⟨nx, m + 1, hx, hy⟩)
                  (Fin.last m).castSucc = Fin.last (m + 1) := by
                apply Fin.ext; change (m + 1) % (m + 1 + 1) = m + 1
                exact Nat.mod_eq_of_lt (Nat.lt_succ_self (m + 1))
              have hX2 : cfg'.linkX i
                  (Grid.nextY (Grid.splitY ⟨nx, m + 1, hx, hy⟩) (Fin.last m).castSucc) =
                  vX i := by
                rw [hnext]
                change (if h : m + 1 < m + 1 then _ else vX i) = vX i
                rw [dite_eq_right (Nat.lt_irrefl (m + 1))]
              have hjLast : jLast = Fin.last m := Fin.ext (by change (m + 1) - 1 = m; omega0)
              unfold plaquetteInt
              rw [hX1, hY1, hX2, hY2, hjLast]; ring0
    omega0
  -- Now combine `hColEdge` and `hColPlaq` across all `i : Fin g.nx`!
  have hDiffAll :
      discreteChern cfg' - discreteChern cfg =
      finSumInt (fun i : Fin g.nx =>
        (rayCocycle (vX i) (Canonical.conj (vX i)) +
          rayCocycle (aY i) (Canonical.conj (aY i)) +
          rayCocycle (bY i) (Canonical.conj (bY i)) -
          rayCocycle (cfg.linkY i jLast) (Canonical.conj (cfg.linkY i jLast))) -
        (plaquetteCocycle (cfg.linkX i jLast) (aY (g.nextX i))
            (Canonical.conj (vX i)) (Canonical.conj (aY i)) +
          plaquetteCocycle (vX i) (bY (g.nextX i))
            (Canonical.conj (cfg.linkX i j0)) (Canonical.conj (bY i)) -
          plaquetteInt cfg i jLast)) := by
    unfold discreteChern Grid.gridSumInt
    rw [finSumInt_sub]
    have hE := finSumInt_congr hColEdge
    have hP := finSumInt_congr hColPlaq
    rw [finSumInt_sub] at hE hP
    rw [← hE, ← hP]
    exact (show ∀ a b c d : Int, (a - b) - (c - d) = (a - c) - (b - d) from
      fun _ _ _ _ => by ring0) _ _ _ _
  -- Apply `rayCocycle_add_conj` on `aY i * bY i = cfg.linkY i jLast` AND `plaquetteCocycle_split`!
  have hPoint : ∀ i : Fin g.nx,
      (rayCocycle (vX i) (Canonical.conj (vX i)) +
        rayCocycle (aY i) (Canonical.conj (aY i)) +
        rayCocycle (bY i) (Canonical.conj (bY i)) -
        rayCocycle (cfg.linkY i jLast) (Canonical.conj (cfg.linkY i jLast))) -
      (plaquetteCocycle (cfg.linkX i jLast) (aY (g.nextX i))
          (Canonical.conj (vX i)) (Canonical.conj (aY i)) +
        plaquetteCocycle (vX i) (bY (g.nextX i))
          (Canonical.conj (cfg.linkX i j0)) (Canonical.conj (bY i)) -
        plaquetteInt cfg i jLast) =
      rayCocycle (hBot i) (hTop i) +
        (rayCocycle (aY i) (bY i) - rayCocycle (aY (g.nextX i)) (bY (g.nextX i))) := by
    intro i
    have hnextLast : g.nextY jLast = j0 := by
      apply Fin.ext
      change ((g.ny - 1) + 1) % g.ny = 0
      rw [Nat.sub_add_cancel g.hy, Nat.mod_self]
    have hconj1 := rayCocycle_add_conj (haY i) (hbY i)
    rw [hfac i] at hconj1
    have hsp := plaquetteCocycle_split
      (cfg.linkX_ne_zero i jLast) (haY (g.nextX i)) (hbY (g.nextX i))
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i j0))
      (Canonical.conj_ne_zero (haY i)) (Canonical.conj_ne_zero (hbY i))
      (hvX i)
    have hPlaqEq : plaquetteInt cfg i jLast =
        plaquetteCocycle (cfg.linkX i jLast) (aY (g.nextX i) * bY (g.nextX i))
          (Canonical.conj (cfg.linkX i j0)) (Canonical.conj (bY i) * Canonical.conj (aY i)) := by
      unfold plaquetteInt
      rw [hnextLast, hfac (g.nextX i), ← hfac i, Canonical.conj_mul]
      have hc : Canonical.conj (aY i) * Canonical.conj (bY i) =
          Canonical.conj (bY i) * Canonical.conj (aY i) := by ring0
      rw [hc]
    rw [hPlaqEq]
    rw [rayCocycle_comm (Canonical.conj (bY i)) (Canonical.conj (aY i))] at hsp
    dsimp only [hBot, hTop, jLast] at hconj1 hsp ⊢
    omega0
  rw [hDiffAll, finSumInt_congr hPoint, finSumInt_add, finSumInt_sub]
  have hsh : finSumInt (fun i : Fin g.nx => rayCocycle (aY (g.nextX i)) (bY (g.nextX i))) =
      finSumInt (fun i : Fin g.nx => rayCocycle (aY i) (bY i)) :=
    finSumInt_shift g.hx (fun i => rayCocycle (aY i) (bY i))
  rw [hsh]
  ring0

/-- Row-subdivision invariance: splitting the last row preserves `discreteChern` whenever every
split sub-plaquette holonomy stays in the open right half-plane `Re > 0`. -/
theorem chern_splitLastRow_invariant {g : Grid} (cfg : LinkConfig g)
    (aY bY vX : Fin g.nx → Canonical)
    (haY : ∀ i, aY i ≠ 0) (hbY : ∀ i, bY i ≠ 0) (hvX : ∀ i, vX i ≠ 0)
    (hfac : ∀ i, aY i * bY i = cfg.linkY i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩)
    (hBotPos : ∀ i : Fin g.nx,
      0 < (cfg.linkX i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩ * aY (g.nextX i) *
        Canonical.conj (vX i) * Canonical.conj (aY i)).re)
    (hTopPos : ∀ i : Fin g.nx,
      0 < (vX i * bY (g.nextX i) * Canonical.conj (cfg.linkX i ⟨0, g.hy⟩) *
        Canonical.conj (bY i)).re) :
    discreteChern (cfg.splitLastRow aY bY vX haY hbY hvX) = discreteChern cfg := by
  have h := chern_splitLastRow_diff cfg aY bY vX haY hbY hvX hfac
  have h0 : finSumInt (fun i : Fin g.nx =>
      rayCocycle
        (cfg.linkX i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩ * aY (g.nextX i) *
          Canonical.conj (vX i) * Canonical.conj (aY i))
        (vX i * bY (g.nextX i) * Canonical.conj (cfg.linkX i ⟨0, g.hy⟩) *
          Canonical.conj (bY i))) = 0 := by
    rw [finSumInt_congr (fun i => rayCocycle_rightHalfPlane_zero (hBotPos i) (hTopPos i)),
      finSumInt_zero]
  dsimp only at h
  rw [h0] at h
  omega0

private theorem re_pos_mul_not_negReal {a b : Canonical} (ha : 0 < a.re) (hb : 0 < b.re) :
    ¬((a * b).im = 0 ∧ (a * b).re < 0) := by
  rintro ⟨him0, hreNeg⟩
  have hId : a.re * (a * b).re + a.im * (a * b).im = (a.re * a.re + a.im * a.im) * b.re := by
    change a.re * (a.re * b.re - a.im * b.im) + a.im * (a.re * b.im + a.im * b.re) =
      (a.re * a.re + a.im * a.im) * b.re
    ring0
  rw [him0, mul_zero, add_zero] at hId
  have haSqPos : 0 < a.re * a.re := mul_pos_direct ha ha
  have himSqNn : 0 ≤ a.im * a.im := by
    have h := sq_nonneg_direct a.im
    have hr : a.im ^ 2 = a.im * a.im := by ring0
    rw [hr] at h; exact h
  have hNormPos : 0 < a.re * a.re + a.im * a.im := add_pos_of_pos_of_nonneg_direct haSqPos himSqNn
  have hRhsPos : 0 < (a.re * a.re + a.im * a.im) * b.re := mul_pos_direct hNormPos hb
  have hLhsNeg : a.re * (a * b).re < 0 := by
    have h := mul_pos_direct ha (by
      have h1 := add_lt_add_right_direct hreNeg (-(a * b).re)
      have hL : (a * b).re + -(a * b).re = 0 := by ring0
      have hR : (0 : Rational) + -(a * b).re = -(a * b).re := by ring0
      rw [hL, hR] at h1; exact h1)
    have h2 := add_lt_add_right_direct h (a.re * (a * b).re)
    have hL : (0 : Rational) + a.re * (a * b).re = a.re * (a * b).re := by ring0
    have hR : a.re * -(a * b).re + a.re * (a * b).re = 0 := by ring0
    rw [hL, hR] at h2; exact h2
  rw [hId] at hLhsNeg
  exact hLhsNeg.2 hRhsPos.1

private theorem canonical_normSq_pos_local {u : Canonical} (hu : u ≠ 0) :
    0 < Canonical.normSq u := by
  have h := Purelib.Data.Gaussian.Norm.Basic.normSq_pos hu
  rwa [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical] at h

/-- Column-subdivision invariance: splitting the last column preserves `discreteChern` whenever
every split sub-plaquette holonomy satisfies `Re > 0` (no condition needed on unsplit plaquettes!). -/
theorem chern_splitLastCol_invariant {g : Grid} (cfg : LinkConfig g)
    (aX bX vY : Fin g.ny → Canonical)
    (haX : ∀ j, aX j ≠ 0) (hbX : ∀ j, bX j ≠ 0) (hvY : ∀ j, vY j ≠ 0)
    (hfac : ∀ j, aX j * bX j = cfg.linkX ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j)
    (hLeftPos : ∀ j : Fin g.ny,
      0 < (cfg.linkY ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j * aX (g.nextY j) *
        Canonical.conj (vY j) * Canonical.conj (aX j)).re)
    (hRightPos : ∀ j : Fin g.ny,
      0 < (vY j * bX (g.nextY j) * Canonical.conj (cfg.linkY ⟨0, g.hx⟩ j) *
        Canonical.conj (bX j)).re) :
    discreteChern (cfg.splitLastCol aX bX vY haX hbX hvY) = discreteChern cfg := by
  let cfgT := cfg.transpose
  let cfgT' := cfgT.splitLastRow aX bX vY haX hbX hvY
  have hSplitT : discreteChern cfgT' = discreteChern cfgT :=
    chern_splitLastRow_invariant cfgT aX bX vY haX hbX hvY hfac hLeftPos hRightPos
  have hAdd1 := chern_transpose_add cfg
  have hAdd2 := chern_transpose_add cfgT'
  have hnotCutOfRePos : ∀ {z : Canonical}, 0 < z.re → ¬(z.im = 0 ∧ z.re < 0) :=
    fun hz h => h.2.2 hz.1
  have hCutZeroOfRePos : ∀ {z : Canonical}, z ≠ 0 → 0 < z.re →
      rayCocycle z (Canonical.conj z) = 0 := fun hnz hre => by
    rw [rayCocycle_conj hnz, ite_eq_right (hnotCutOfRePos hre)]
  -- Show the total plaquette-cut sum is identical between `cfgT'` and `cfg`!
  have hCutEq :
      g.transpose.splitY.gridSumInt
          (fun j i => rayCocycle (cfgT'.holonomy j i) (Canonical.conj (cfgT'.holonomy j i))) =
        g.gridSumInt
          (fun i j => rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j))) := by
    rw [← g.gridSumInt_transpose (fun i j =>
      rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j)))]
    change finSumInt (fun j : Fin g.ny => finSumInt (fun i : Fin (g.nx + 1) =>
        rayCocycle (cfgT'.holonomy j i) (Canonical.conj (cfgT'.holonomy j i)))) =
      finSumInt (fun j : Fin g.ny => finSumInt (fun i : Fin g.nx =>
        rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j))))
    apply finSumInt_congr
    intro j
    rw [finSumInt_snoc (fun i : Fin (g.nx + 1) =>
      rayCocycle (cfgT'.holonomy j i) (Canonical.conj (cfgT'.holonomy j i)))]
    -- The new last entry `i = Fin.last g.nx` has `Re > 0`, hence cut = 0!
    have hLastCut0 : rayCocycle (cfgT'.holonomy j (Fin.last g.nx))
        (Canonical.conj (cfgT'.holonomy j (Fin.last g.nx))) = 0 := by
      have hPos : 0 < (cfgT'.holonomy j (Fin.last g.nx)).re := by
        unfold LinkConfig.holonomy
        have h1 : cfgT'.linkX j (Fin.last g.nx) = vY j := by
          change (if h : g.nx < g.nx then _ else vY j) = vY j
          rw [dite_eq_right (Nat.lt_irrefl g.nx)]
        have h2 : cfgT'.linkY (g.transpose.splitY.nextX j) (Fin.last g.nx) = bX (g.nextY j) := by
          change (if h1 : g.nx + 1 < g.nx then _ else if g.nx + 1 = g.nx then _ else bX (g.nextY j)) = _
          rw [dite_eq_right (by omega0), ite_eq_right (by omega0)]
        have hnext : g.transpose.splitY.nextY (Fin.last g.nx) = ⟨0, Nat.zero_lt_succ g.nx⟩ := by
          apply Fin.ext; change (g.nx + 1) % (g.nx + 1) = 0; exact Nat.mod_self (g.nx + 1)
        have h3 : cfgT'.linkX j (g.transpose.splitY.nextY (Fin.last g.nx)) = cfg.linkY ⟨0, g.hx⟩ j := by
          rw [hnext]
          change (if h : 0 < g.nx then cfg.linkY ⟨0, h⟩ j else vY j) = _
          rw [dite_eq_left g.hx]
        have h4 : cfgT'.linkY j (Fin.last g.nx) = bX j := by
          change (if h1 : g.nx + 1 < g.nx then _ else if g.nx + 1 = g.nx then _ else bX j) = bX j
          rw [dite_eq_right (by omega0), ite_eq_right (by omega0)]
        rw [h1, h2, h3, h4]
        exact hRightPos j
      exact hCutZeroOfRePos (cfgT'.holonomy_ne_zero j (Fin.last g.nx)) hPos
    rw [hLastCut0, add_zero]
    apply finSumInt_congr
    intro i
    by_cases hpen : i.val + 1 = g.nx
    · -- Penultimate entry `i = nx - 1`: BOTH `cfgT'` (left sub-plaquette) and `cfg` (product of
      -- `hL * hR` up to positive scaling `normSq (vY j)`) avoid the negative real cut, so both are 0!
      have hiVal : i.val = g.nx - 1 := by omega0
      have hiEq : i = ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ := Fin.ext hiVal
      have hLeftCut0 : rayCocycle (cfgT'.holonomy j i.castSucc)
          (Canonical.conj (cfgT'.holonomy j i.castSucc)) = 0 := by
        have hPos : 0 < (cfgT'.holonomy j i.castSucc).re := by
          unfold LinkConfig.holonomy
          have h1 : cfgT'.linkX j i.castSucc = cfg.linkY ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j := by
            change (if h : i.val < g.nx then cfg.linkY ⟨i.val, h⟩ j else vY j) = _
            rw [dite_eq_left i.isLt]; congr 1
          have h2 : cfgT'.linkY (g.transpose.splitY.nextX j) i.castSucc = aX (g.nextY j) := by
            change (if h1 : i.val + 1 < g.nx then _ else if i.val + 1 = g.nx then aX (g.nextY j) else _) = _
            rw [dite_eq_right (by omega0), ite_eq_left hpen]
          have hnext : g.transpose.splitY.nextY i.castSucc = Fin.last g.nx := by
            apply Fin.ext; change (i.val + 1) % (g.nx + 1) = g.nx
            rw [hpen, Nat.mod_eq_of_lt (Nat.lt_succ_self g.nx)]
          have h3 : cfgT'.linkX j (g.transpose.splitY.nextY i.castSucc) = vY j := by
            rw [hnext]
            change (if h : g.nx < g.nx then _ else vY j) = vY j
            rw [dite_eq_right (Nat.lt_irrefl g.nx)]
          have h4 : cfgT'.linkY j i.castSucc = aX j := by
            change (if h1 : i.val + 1 < g.nx then _ else if i.val + 1 = g.nx then aX j else _) = _
            rw [dite_eq_right (by omega0), ite_eq_left hpen]
          rw [h1, h2, h3, h4]
          exact hLeftPos j
        exact hCutZeroOfRePos (cfgT'.holonomy_ne_zero j i.castSucc) hPos
      have hCoarseCut0 : rayCocycle (cfg.holonomy i j) (Canonical.conj (cfg.holonomy i j)) = 0 := by
        let hL := cfg.linkY ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j * aX (g.nextY j) *
          Canonical.conj (vY j) * Canonical.conj (aX j)
        let hR := vY j * bX (g.nextY j) * Canonical.conj (cfg.linkY ⟨0, g.hx⟩ j) *
          Canonical.conj (bX j)
        have hProdEq : hL * hR = scale (Canonical.normSq (vY j)) (Canonical.conj (cfg.holonomy i j)) := by
          have hNextLast : g.nextX i = ⟨0, g.hx⟩ := by
            apply Fin.ext; change (i.val + 1) % g.nx = 0; rw [hpen, Nat.mod_self]
          have hConjHol : Canonical.conj (cfg.holonomy i j) =
              cfg.linkY i j * cfg.linkX i (g.nextY j) *
                Canonical.conj (cfg.linkY (g.nextX i) j) * Canonical.conj (cfg.linkX i j) := by
            unfold LinkConfig.holonomy
            rw [Canonical.conj_mul, Canonical.conj_mul, Canonical.conj_mul,
              Canonical.conj_conj, Canonical.conj_conj]
            ring0
          rw [hConjHol, hNextLast, hiEq, ← hfac (g.nextY j), ← hfac j, Canonical.conj_mul]
          have hMulConj : vY j * Canonical.conj (vY j) = ⟨Canonical.normSq (vY j), 0⟩ :=
            Canonical.mul_conj (vY j)
          have hAlg : hL * hR = (vY j * Canonical.conj (vY j)) *
              (cfg.linkY ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j * (aX (g.nextY j) * bX (g.nextY j)) *
                Canonical.conj (cfg.linkY ⟨0, g.hx⟩ j) *
                (Canonical.conj (aX j) * Canonical.conj (bX j))) := by
            dsimp only [hL, hR]; ring0
          rw [hAlg, hMulConj]
          apply Purelib.Data.Gaussian.Basic.ext
          · change Canonical.normSq (vY j) * _ - 0 * _ = Canonical.normSq (vY j) * _; ring0
          · change Canonical.normSq (vY j) * _ + 0 * _ = Canonical.normSq (vY j) * _; ring0
        have hNotCut : ¬((hL * hR).im = 0 ∧ (hL * hR).re < 0) :=
          re_pos_mul_not_negReal (hLeftPos j) (hRightPos j)
        have hNeOfRePos : ∀ {z : Canonical}, 0 < z.re → z ≠ 0 := fun hz h0 =>
          hz.2 (by rw [h0]; exact le_refl 0)
        have hProdNe : hL * hR ≠ 0 :=
          Purelib.Data.Gaussian.Field.mul_ne_zero_direct
            (hNeOfRePos (hLeftPos j)) (hNeOfRePos (hRightPos j))
        have hCutProd : rayCocycle (hL * hR) (Canonical.conj (hL * hR)) = 0 := by
          rw [rayCocycle_conj hProdNe, ite_eq_right hNotCut]
        have hConjScale : Canonical.conj (scale (Canonical.normSq (vY j)) (Canonical.conj (cfg.holonomy i j))) =
            scale (Canonical.normSq (vY j)) (cfg.holonomy i j) := by
          apply Purelib.Data.Gaussian.Basic.ext
          · rfl
          · change -(Canonical.normSq (vY j) * -(cfg.holonomy i j).im) =
              Canonical.normSq (vY j) * (cfg.holonomy i j).im
            ring0
        rw [hProdEq, hConjScale] at hCutProd
        have hNormPos := canonical_normSq_pos_local (hvY j)
        rw [rayCocycle_posScale hNormPos hNormPos, rayCocycle_comm] at hCutProd
        exact hCutProd
      rw [hLeftCut0, hCoarseCut0]
    · -- Unsplit plaquettes `i < g.nx - 1`: `cfgT'.holonomy j i.castSucc = conj (cfg.holonomy i j)`!
      have hiLt1 : i.val + 1 < g.nx := by omega0
      have hHolEq : cfgT'.holonomy j i.castSucc = Canonical.conj (cfg.holonomy i j) := by
        unfold LinkConfig.holonomy
        have h1 : cfgT'.linkX j i.castSucc = cfg.linkY i j := by
          change (if h : i.val < g.nx then cfg.linkY ⟨i.val, h⟩ j else vY j) = _
          rw [dite_eq_left i.isLt]
        have h2 : cfgT'.linkY (g.transpose.splitY.nextX j) i.castSucc = cfg.linkX i (g.nextY j) := by
          change (if h1 : i.val + 1 < g.nx then cfg.linkX ⟨i.val, _⟩ (g.nextY j) else _) = _
          rw [dite_eq_left hiLt1]
        have hnext1 : g.transpose.splitY.nextY i.castSucc = ⟨i.val + 1, Nat.lt_succ_of_lt hiLt1⟩ := by
          apply Fin.ext; change (i.val + 1) % (g.nx + 1) = i.val + 1
          exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hiLt1)
        have hnext2 : g.nextX i = ⟨i.val + 1, hiLt1⟩ := by
          apply Fin.ext; change (i.val + 1) % g.nx = i.val + 1
          exact Nat.mod_eq_of_lt hiLt1
        have h3 : cfgT'.linkX j (g.transpose.splitY.nextY i.castSucc) = cfg.linkY (g.nextX i) j := by
          rw [hnext1, hnext2]
          change (if h : i.val + 1 < g.nx then cfg.linkY ⟨i.val + 1, h⟩ j else vY j) = _
          rw [dite_eq_left hiLt1]
        have h4 : cfgT'.linkY j i.castSucc = cfg.linkX i j := by
          change (if h1 : i.val + 1 < g.nx then cfg.linkX ⟨i.val, _⟩ j else _) = _
          rw [dite_eq_left hiLt1]
        rw [h1, h2, h3, h4, Canonical.conj_mul, Canonical.conj_mul, Canonical.conj_mul,
          Canonical.conj_conj, Canonical.conj_conj]
        ring0
      rw [hHolEq, Canonical.conj_conj, rayCocycle_comm]
  rw [hCutEq] at hAdd2
  dsimp only [cfgT] at hSplitT
  change discreteChern cfgT'.transpose = discreteChern cfg
  omega0

/-! ## Cyclic shifts, pointwise extensionality, and edgewise product additivity -/

/-- Two link configurations with identical edge values have the same `discreteChern`. -/
theorem chern_eq_of_links_eq {g : Grid} (cfg₁ cfg₂ : LinkConfig g)
    (hX : ∀ i j, cfg₁.linkX i j = cfg₂.linkX i j)
    (hY : ∀ i j, cfg₁.linkY i j = cfg₂.linkY i j) :
    discreteChern cfg₁ = discreteChern cfg₂ := by
  unfold discreteChern
  have hE : g.gridSumInt (fun i j =>
      rayCocycle (cfg₁.linkX i j) (Canonical.conj (cfg₁.linkX i j)) +
      rayCocycle (cfg₁.linkY i j) (Canonical.conj (cfg₁.linkY i j))) =
      g.gridSumInt (fun i j =>
      rayCocycle (cfg₂.linkX i j) (Canonical.conj (cfg₂.linkX i j)) +
      rayCocycle (cfg₂.linkY i j) (Canonical.conj (cfg₂.linkY i j))) :=
    g.gridSumInt_congr (fun i j => by rw [hX i j, hY i j])
  have hP : g.gridSumInt (fun i j => plaquetteInt cfg₁ i j) =
      g.gridSumInt (fun i j => plaquetteInt cfg₂ i j) :=
    g.gridSumInt_congr (fun i j => by
      unfold plaquetteInt
      rw [hX i j, hY (g.nextX i) j, hX i (g.nextY j), hY i j])
  rw [hE, hP]

/-- Cyclic horizontal shift invariance of `discreteChern`. -/
theorem chern_shiftX {g : Grid} (cfg : LinkConfig g) :
    discreteChern cfg.shiftX = discreteChern cfg := by
  unfold discreteChern
  have hE : g.gridSumInt (fun i j =>
      rayCocycle (cfg.shiftX.linkX i j) (Canonical.conj (cfg.shiftX.linkX i j)) +
      rayCocycle (cfg.shiftX.linkY i j) (Canonical.conj (cfg.shiftX.linkY i j))) =
      g.gridSumInt (fun i j =>
      rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
      rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) :=
    g.gridSumInt_shiftX (fun i j =>
      rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
      rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)))
  have hP : g.gridSumInt (fun i j => plaquetteInt cfg.shiftX i j) =
      g.gridSumInt (fun i j => plaquetteInt cfg i j) :=
    g.gridSumInt_shiftX (fun i j => plaquetteInt cfg i j)
  rw [hE, hP]

/-- Cyclic vertical shift invariance of `discreteChern`. -/
theorem chern_shiftY {g : Grid} (cfg : LinkConfig g) :
    discreteChern cfg.shiftY = discreteChern cfg := by
  unfold discreteChern
  have hE : g.gridSumInt (fun i j =>
      rayCocycle (cfg.shiftY.linkX i j) (Canonical.conj (cfg.shiftY.linkX i j)) +
      rayCocycle (cfg.shiftY.linkY i j) (Canonical.conj (cfg.shiftY.linkY i j))) =
      g.gridSumInt (fun i j =>
      rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
      rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) :=
    g.gridSumInt_shiftY (fun i j =>
      rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j)) +
      rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j)))
  have hP : g.gridSumInt (fun i j => plaquetteInt cfg.shiftY i j) =
      g.gridSumInt (fun i j => plaquetteInt cfg i j) :=
    g.gridSumInt_shiftY (fun i j => plaquetteInt cfg i j)
  rw [hE, hP]

/-- Exact unconditional product Chern defect formula: for ANY two `LinkConfig`s on the same
torus grid (no sector or right-half-plane assumptions!),
`discreteChern (cfg₁.mul cfg₂) - discreteChern cfg₁ - discreteChern cfg₂ = - ∑_□ w(h₁, h₂)`. -/
theorem chern_mul_diff {g : Grid} (cfg₁ cfg₂ : LinkConfig g) :
    discreteChern (cfg₁.mul cfg₂) - discreteChern cfg₁ - discreteChern cfg₂ =
      -g.gridSumInt (fun i j => rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j)) := by
  let cfg' := cfg₁.mul cfg₂
  have hEdge :
      g.gridSumInt (fun i j =>
        rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
        rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
      g.gridSumInt (fun i j =>
        rayCocycle (cfg₁.linkX i j) (Canonical.conj (cfg₁.linkX i j)) +
        rayCocycle (cfg₁.linkY i j) (Canonical.conj (cfg₁.linkY i j))) -
      g.gridSumInt (fun i j =>
        rayCocycle (cfg₂.linkX i j) (Canonical.conj (cfg₂.linkX i j)) +
        rayCocycle (cfg₂.linkY i j) (Canonical.conj (cfg₂.linkY i j))) =
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i j)) (Canonical.conj (cfg₂.linkX i j)) +
          rayCocycle (cfg₁.linkY i j) (cfg₂.linkY i j) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) := by
    rw [← g.gridSumInt_sub, ← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hX := rayCocycle_add_conj (cfg₁.linkX_ne_zero i j) (cfg₂.linkX_ne_zero i j)
    have hY := rayCocycle_add_conj (cfg₁.linkY_ne_zero i j) (cfg₂.linkY_ne_zero i j)
    change (rayCocycle (cfg₁.linkX i j * cfg₂.linkX i j)
          (Canonical.conj (cfg₁.linkX i j * cfg₂.linkX i j)) +
        rayCocycle (cfg₁.linkY i j * cfg₂.linkY i j)
          (Canonical.conj (cfg₁.linkY i j * cfg₂.linkY i j))) - _ - _ = _
    omega0
  have hPlaq :
      g.gridSumInt (fun i j => plaquetteInt cfg' i j) -
      g.gridSumInt (fun i j => plaquetteInt cfg₁ i j) -
      g.gridSumInt (fun i j => plaquetteInt cfg₂ i j) =
      g.gridSumInt (fun i j =>
        rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j) -
        (rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (cfg₁.linkY (g.nextX i) j) (cfg₂.linkY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i (g.nextY j)))
            (Canonical.conj (cfg₂.linkX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) := by
    rw [← g.gridSumInt_sub, ← g.gridSumInt_sub]
    apply g.gridSumInt_congr
    intro i j
    have hp := plaquetteCocycle_mul_perturbation
      (cfg₁.linkX_ne_zero i j) (cfg₁.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg₁.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg₁.linkY_ne_zero i j))
      (cfg₂.linkX_ne_zero i j) (cfg₂.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg₂.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg₂.linkY_ne_zero i j))
    have hc3 : Canonical.conj (cfg₁.linkX i (g.nextY j) * cfg₂.linkX i (g.nextY j)) =
        Canonical.conj (cfg₁.linkX i (g.nextY j)) * Canonical.conj (cfg₂.linkX i (g.nextY j)) :=
      Canonical.conj_mul _ _
    have hc4 : Canonical.conj (cfg₁.linkY i j * cfg₂.linkY i j) =
        Canonical.conj (cfg₁.linkY i j) * Canonical.conj (cfg₂.linkY i j) :=
      Canonical.conj_mul _ _
    unfold plaquetteInt LinkConfig.holonomy
    change plaquetteCocycle (cfg₁.linkX i j * cfg₂.linkX i j)
        (cfg₁.linkY (g.nextX i) j * cfg₂.linkY (g.nextX i) j)
        (Canonical.conj (cfg₁.linkX i (g.nextY j) * cfg₂.linkX i (g.nextY j)))
        (Canonical.conj (cfg₁.linkY i j * cfg₂.linkY i j)) - _ - _ = _
    rw [hc3, hc4]
    omega0
  have hShiftEq :
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i j)) (Canonical.conj (cfg₂.linkX i j)) +
          rayCocycle (cfg₁.linkY i j) (cfg₂.linkY i j) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) =
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (cfg₁.linkY (g.nextX i) j) (cfg₂.linkY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i (g.nextY j)))
            (Canonical.conj (cfg₂.linkX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) := by
    have hsX := g.gridSumInt_shiftY (fun i j =>
      rayCocycle (Canonical.conj (cfg₁.linkX i j)) (Canonical.conj (cfg₂.linkX i j)))
    have hsY := g.gridSumInt_shiftX (fun i j => rayCocycle (cfg₁.linkY i j) (cfg₂.linkY i j))
    have hNeg : ∀ f : Fin g.nx → Fin g.ny → Int,
        g.gridSumInt (fun i j => -f i j) = -g.gridSumInt f := fun f => by
      unfold Grid.gridSumInt
      rw [finSumInt_congr (fun i => finSumInt_neg (f i)), finSumInt_neg]
    rw [hNeg, hNeg, g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add, hsX, hsY]
    ring0
  have hPlaqSplit :
      g.gridSumInt (fun i j =>
        rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j) -
        (rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (cfg₁.linkY (g.nextX i) j) (cfg₂.linkY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i (g.nextY j)))
            (Canonical.conj (cfg₂.linkX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) =
      g.gridSumInt (fun i j => rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j)) +
      g.gridSumInt (fun i j =>
        -(rayCocycle (cfg₁.linkX i j) (cfg₂.linkX i j) +
          rayCocycle (cfg₁.linkY (g.nextX i) j) (cfg₂.linkY (g.nextX i) j) +
          rayCocycle (Canonical.conj (cfg₁.linkX i (g.nextY j)))
            (Canonical.conj (cfg₂.linkX i (g.nextY j))) +
          rayCocycle (Canonical.conj (cfg₁.linkY i j)) (Canonical.conj (cfg₂.linkY i j)))) := by
    rw [← g.gridSumInt_add]
    apply g.gridSumInt_congr
    intro i j; omega0
  rw [hPlaqSplit] at hPlaq
  unfold discreteChern
  change (g.gridSumInt (fun i j =>
        rayCocycle (cfg'.linkX i j) (Canonical.conj (cfg'.linkX i j)) +
        rayCocycle (cfg'.linkY i j) (Canonical.conj (cfg'.linkY i j))) -
      g.gridSumInt (fun i j => plaquetteInt cfg' i j)) - _ - _ = _
  omega0

/-- Exact unconditional perturbation defect formula: for ANY nonzero edge perturbations `dX, dY`,
`discreteChern (cfg.perturb dX dY ...) - discreteChern cfg = discreteChern δCfg - ∑_□ w(h_□, Δ_□)`. -/
theorem chern_perturbation_diff {g : Grid} (cfg : LinkConfig g)
    (dX dY : Fin g.nx → Fin g.ny → Canonical)
    (hdXnz : ∀ i j, dX i j ≠ 0) (hdYnz : ∀ i j, dY i j ≠ 0) :
    let δCfg : LinkConfig g := ⟨dX, dY, hdXnz, hdYnz⟩
    discreteChern (cfg.perturb dX dY hdXnz hdYnz) - discreteChern cfg =
      discreteChern δCfg -
      g.gridSumInt (fun i j => rayCocycle (cfg.holonomy i j) (δCfg.holonomy i j)) := by
  intro δCfg
  have hEq : discreteChern (cfg.perturb dX dY hdXnz hdYnz) = discreteChern (cfg.mul δCfg) :=
    chern_eq_of_links_eq _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hEq]
  have hDiff := chern_mul_diff cfg δCfg
  omega0

/-- Additivity of `discreteChern` under edgewise link product whenever every plaquette holonomy
pair has vanishing ray cocycle `rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j) = 0`
(strictly weaker than requiring `Re > 0` on both configurations!). -/
theorem chern_mul_add {g : Grid} (cfg₁ cfg₂ : LinkConfig g)
    (hZero : ∀ i j, rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j) = 0) :
    discreteChern (cfg₁.mul cfg₂) = discreteChern cfg₁ + discreteChern cfg₂ := by
  have hDiff := chern_mul_diff cfg₁ cfg₂
  have h0 : g.gridSumInt (fun i j => rayCocycle (cfg₁.holonomy i j) (cfg₂.holonomy i j)) = 0 := by
    rw [g.gridSumInt_congr hZero]
    unfold Grid.gridSumInt
    rw [finSumInt_congr (fun _ => finSumInt_zero), finSumInt_zero]
  rw [h0] at hDiff
  omega0

/-- Right-half-plane specialization of `chern_mul_add`. -/
theorem chern_mul_add_of_re_pos {g : Grid} (cfg₁ cfg₂ : LinkConfig g)
    (hHol₁ : ∀ i j, 0 < (cfg₁.holonomy i j).re)
    (hHol₂ : ∀ i j, 0 < (cfg₂.holonomy i j).re) :
    discreteChern (cfg₁.mul cfg₂) = discreteChern cfg₁ + discreteChern cfg₂ :=
  chern_mul_add cfg₁ cfg₂ (fun i j => rayCocycle_rightHalfPlane_zero (hHol₁ i j) (hHol₂ i j))

end

end Purelib.Topology.Chern.DiscreteChern
