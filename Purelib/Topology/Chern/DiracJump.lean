module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# 3D discrete Stokes cancellation and rational Dirac chirality jumps

Formulates the closed 2-sphere rational 2-cocycle Chern number `sphereBoxChern` on
a 6-face oriented 3-box, proves exact 3D discrete Stokes cancellation across a
torus slab `T²_grid × {0, 1}` (`chern_diff_eq_sum_voxelCharge`), proves vanishing
of `sphereBoxChern` on every gapped voxel whose 6 face holonomies lie in the
rational half-sector `2 |Im h| ≤ Re h` (`sphereBoxChern_zero_of_halfSector`), and
connects isolated nondegenerate 2D Dirac band-touching points to the sign of their
`3 × 3` rational Dirac Jacobian determinant (verified on QWZ at `m = 2, 0, -2`).
-/

namespace Purelib.Topology.Chern.DiracJump

open Purelib.Data.Gaussian.Basic (Canonical conj conj_mul conj_conj ext)
open Purelib.Data.Gaussian.Basic.Canonical (conj_ne_zero)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid
open Purelib.Topology.Chern.DiscreteChern

public section

/-! ## Reversed-plaquette cocycle law and 6-face closed 2-sphere box Chern number -/

/-- Exact reversed-plaquette cocycle sum identity:
`n(u1, u2, u3, u4) + n(conj u4, conj u3, conj u2, conj u1) = ∑_j w(u_j, conj u_j) - w(h, conj h)`. -/
theorem plaquetteCocycle_add_rev (u1 u2 u3 u4 : Canonical)
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) (h4 : u4 ≠ 0) :
    plaquetteCocycle u1 u2 u3 u4 + plaquetteCocycle (conj u4) (conj u3) (conj u2) (conj u1) =
      rayCocycle u1 (conj u1) + rayCocycle u2 (conj u2) +
      rayCocycle u3 (conj u3) + rayCocycle u4 (conj u4) -
      rayCocycle (u1 * u2 * u3 * u4) (conj (u1 * u2 * u3 * u4)) :=
  plaquetteCocycle_add_reverse_conj h1 h2 h3 h4

set_option genInjectivity false in
/-- Four nonzero horizontal edge links of one square face (bottom or top) of a 3-box. -/
structure FaceLinks where
  /-- Front `x`-directed edge `(0,0) → (1,0)`. -/
  xFront : Canonical
  /-- Back `x`-directed edge `(0,1) → (1,1)`. -/
  xBack : Canonical
  /-- Left `y`-directed edge `(0,0) → (0,1)`. -/
  yLeft : Canonical
  /-- Right `y`-directed edge `(1,0) → (1,1)`. -/
  yRight : Canonical
  /-- Nonzero witness for `xFront`. -/
  xFront_ne : xFront ≠ 0
  /-- Nonzero witness for `xBack`. -/
  xBack_ne : xBack ≠ 0
  /-- Nonzero witness for `yLeft`. -/
  yLeft_ne : yLeft ≠ 0
  /-- Nonzero witness for `yRight`. -/
  yRight_ne : yRight ≠ 0

constructive_injectivity FaceLinks

set_option genInjectivity false in
/-- Four nonzero vertical edge links oriented from bottom (`z = 0`) to top (`z = 1`) of a 3-box. -/
structure VerticalLinks where
  /-- Vertical edge `(0,0,0) → (0,0,1)`. -/
  frontLeft : Canonical
  /-- Vertical edge `(1,0,0) → (1,0,1)`. -/
  frontRight : Canonical
  /-- Vertical edge `(1,1,0) → (1,1,1)`. -/
  backRight : Canonical
  /-- Vertical edge `(0,1,0) → (0,1,1)`. -/
  backLeft : Canonical
  /-- Nonzero witness for `frontLeft`. -/
  frontLeft_ne : frontLeft ≠ 0
  /-- Nonzero witness for `frontRight`. -/
  frontRight_ne : frontRight ≠ 0
  /-- Nonzero witness for `backRight`. -/
  backRight_ne : backRight ≠ 0
  /-- Nonzero witness for `backLeft`. -/
  backLeft_ne : backLeft ≠ 0

constructive_injectivity VerticalLinks

set_option genInjectivity false in
/-- Complete edge link data of an oriented 6-face 3-box (cube) with 12 nonzero edges:
4 bottom edges `(bx0, by1, bx1, by0)`, 4 top edges `(tx0, ty1, tx1, ty0)`, and
4 vertical edges `(z00, z10, z11, z01)` oriented from bottom (`z=0`) to top (`z=1`). -/
structure CubeLinks where
  /-- Four nonzero horizontal edge links on the bottom (`z = 0`) face. -/
  bottom : FaceLinks
  /-- Four nonzero horizontal edge links on the top (`z = 1`) face. -/
  top : FaceLinks
  /-- Four nonzero vertical edge links from `z = 0` to `z = 1`. -/
  vertical : VerticalLinks

constructive_injectivity CubeLinks

namespace CubeLinks

/-- Bottom front edge `(0,0,0) → (1,0,0)`. -/
abbrev bx0 (c : CubeLinks) : Canonical := c.bottom.xFront

/-- Bottom back edge `(0,1,0) → (1,1,0)`. -/
abbrev bx1 (c : CubeLinks) : Canonical := c.bottom.xBack

/-- Bottom left edge `(0,0,0) → (0,1,0)`. -/
abbrev by0 (c : CubeLinks) : Canonical := c.bottom.yLeft

/-- Bottom right edge `(1,0,0) → (1,1,0)`. -/
abbrev by1 (c : CubeLinks) : Canonical := c.bottom.yRight

/-- Top front edge `(0,0,1) → (1,0,1)`. -/
abbrev tx0 (c : CubeLinks) : Canonical := c.top.xFront

/-- Top back edge `(0,1,1) → (1,1,1)`. -/
abbrev tx1 (c : CubeLinks) : Canonical := c.top.xBack

/-- Top left edge `(0,0,1) → (0,1,1)`. -/
abbrev ty0 (c : CubeLinks) : Canonical := c.top.yLeft

/-- Top right edge `(1,0,1) → (1,1,1)`. -/
abbrev ty1 (c : CubeLinks) : Canonical := c.top.yRight

/-- Vertical edge `(0,0,0) → (0,0,1)`. -/
abbrev z00 (c : CubeLinks) : Canonical := c.vertical.frontLeft

/-- Vertical edge `(1,0,0) → (1,0,1)`. -/
abbrev z10 (c : CubeLinks) : Canonical := c.vertical.frontRight

/-- Vertical edge `(1,1,0) → (1,1,1)`. -/
abbrev z11 (c : CubeLinks) : Canonical := c.vertical.backRight

/-- Vertical edge `(0,1,0) → (0,1,1)`. -/
abbrev z01 (c : CubeLinks) : Canonical := c.vertical.backLeft

/-- Nonzero witness for `bx0`. -/
theorem bx0_ne (c : CubeLinks) : c.bx0 ≠ 0 := c.bottom.xFront_ne

/-- Nonzero witness for `bx1`. -/
theorem bx1_ne (c : CubeLinks) : c.bx1 ≠ 0 := c.bottom.xBack_ne

/-- Nonzero witness for `by0`. -/
theorem by0_ne (c : CubeLinks) : c.by0 ≠ 0 := c.bottom.yLeft_ne

/-- Nonzero witness for `by1`. -/
theorem by1_ne (c : CubeLinks) : c.by1 ≠ 0 := c.bottom.yRight_ne

/-- Nonzero witness for `tx0`. -/
theorem tx0_ne (c : CubeLinks) : c.tx0 ≠ 0 := c.top.xFront_ne

/-- Nonzero witness for `tx1`. -/
theorem tx1_ne (c : CubeLinks) : c.tx1 ≠ 0 := c.top.xBack_ne

/-- Nonzero witness for `ty0`. -/
theorem ty0_ne (c : CubeLinks) : c.ty0 ≠ 0 := c.top.yLeft_ne

/-- Nonzero witness for `ty1`. -/
theorem ty1_ne (c : CubeLinks) : c.ty1 ≠ 0 := c.top.yRight_ne

/-- Nonzero witness for `z00`. -/
theorem z00_ne (c : CubeLinks) : c.z00 ≠ 0 := c.vertical.frontLeft_ne

/-- Nonzero witness for `z10`. -/
theorem z10_ne (c : CubeLinks) : c.z10 ≠ 0 := c.vertical.frontRight_ne

/-- Nonzero witness for `z11`. -/
theorem z11_ne (c : CubeLinks) : c.z11 ≠ 0 := c.vertical.backRight_ne

/-- Nonzero witness for `z01`. -/
theorem z01_ne (c : CubeLinks) : c.z01 ≠ 0 := c.vertical.backLeft_ne

/-- Outward-oriented top face holonomy. -/
@[expose] def holTop (c : CubeLinks) : Canonical :=
  c.tx0 * c.ty1 * conj c.tx1 * conj c.ty0

/-- Outward-oriented bottom face holonomy (reversed relative to `+z`). -/
@[expose] def holBot (c : CubeLinks) : Canonical :=
  c.by0 * c.bx1 * conj c.by1 * conj c.bx0

/-- Outward-oriented front face (`y = 0`) holonomy. -/
@[expose] def holFront (c : CubeLinks) : Canonical :=
  c.bx0 * c.z10 * conj c.tx0 * conj c.z00

/-- Outward-oriented back face (`y = 1`, reversed) holonomy. -/
@[expose] def holBack (c : CubeLinks) : Canonical :=
  c.z01 * c.tx1 * conj c.z11 * conj c.bx1

/-- Outward-oriented right face (`x = 1`) holonomy. -/
@[expose] def holRight (c : CubeLinks) : Canonical :=
  c.by1 * c.z11 * conj c.ty1 * conj c.z10

/-- Outward-oriented left face (`x = 0`, reversed) holonomy. -/
@[expose] def holLeft (c : CubeLinks) : Canonical :=
  c.z00 * c.ty0 * conj c.z01 * conj c.by0

/-- Exact closed 2-sphere rational 2-cocycle Chern number of the 6-face cube boundary `∂B`:
`∑_{e ∈ 12 edges} w(u_e, conj u_e) - ∑_{f ∈ 6 outward faces} n_f`. -/
@[expose] def sphereBoxChern (c : CubeLinks) : Int :=
  (rayCocycle c.bx0 (conj c.bx0) + rayCocycle c.bx1 (conj c.bx1) +
   rayCocycle c.by0 (conj c.by0) + rayCocycle c.by1 (conj c.by1) +
   rayCocycle c.tx0 (conj c.tx0) + rayCocycle c.tx1 (conj c.tx1) +
   rayCocycle c.ty0 (conj c.ty0) + rayCocycle c.ty1 (conj c.ty1) +
   rayCocycle c.z00 (conj c.z00) + rayCocycle c.z10 (conj c.z10) +
   rayCocycle c.z11 (conj c.z11) + rayCocycle c.z01 (conj c.z01)) -
  (plaquetteCocycle c.tx0 c.ty1 (conj c.tx1) (conj c.ty0) +
   plaquetteCocycle c.by0 c.bx1 (conj c.by1) (conj c.bx0) +
   plaquetteCocycle c.bx0 c.z10 (conj c.tx0) (conj c.z00) +
   plaquetteCocycle c.z01 c.tx1 (conj c.z11) (conj c.bx1) +
   plaquetteCocycle c.by1 c.z11 (conj c.ty1) (conj c.z10) +
   plaquetteCocycle c.z00 c.ty0 (conj c.z01) (conj c.by0))

end CubeLinks

/-! ## Exact 3D discrete Stokes theorem on a periodic torus slab `T²_grid × {0, 1}` -/

/-- Extract the 6-face `CubeLinks` of voxel `(i, j)` in the torus slab between
`cfgBot` and `cfgTop` connected by vertical links `linkZ`. -/
@[expose] def slabVoxel {g : Grid} (cfgBot cfgTop : LinkConfig g)
    (linkZ : Fin g.nx → Fin g.ny → Canonical)
    (hZ : ∀ i j, linkZ i j ≠ 0) (i : Fin g.nx) (j : Fin g.ny) : CubeLinks where
  bottom :=
    { xFront := cfgBot.linkX i j
      xBack := cfgBot.linkX i (g.nextY j)
      yLeft := cfgBot.linkY i j
      yRight := cfgBot.linkY (g.nextX i) j
      xFront_ne := cfgBot.linkX_ne_zero i j
      xBack_ne := cfgBot.linkX_ne_zero i (g.nextY j)
      yLeft_ne := cfgBot.linkY_ne_zero i j
      yRight_ne := cfgBot.linkY_ne_zero (g.nextX i) j }
  top :=
    { xFront := cfgTop.linkX i j
      xBack := cfgTop.linkX i (g.nextY j)
      yLeft := cfgTop.linkY i j
      yRight := cfgTop.linkY (g.nextX i) j
      xFront_ne := cfgTop.linkX_ne_zero i j
      xBack_ne := cfgTop.linkX_ne_zero i (g.nextY j)
      yLeft_ne := cfgTop.linkY_ne_zero i j
      yRight_ne := cfgTop.linkY_ne_zero (g.nextX i) j }
  vertical :=
    { frontLeft := linkZ i j
      frontRight := linkZ (g.nextX i) j
      backRight := linkZ (g.nextX i) (g.nextY j)
      backLeft := linkZ i (g.nextY j)
      frontLeft_ne := hZ i j
      frontRight_ne := hZ (g.nextX i) j
      backRight_ne := hZ (g.nextX i) (g.nextY j)
      backLeft_ne := hZ i (g.nextY j) }

private theorem rayCocycle_conj_of_not_negReal {z : Canonical} (hz : z ≠ 0)
    (hNot : ¬(z.im = 0 ∧ z.re < 0)) :
    rayCocycle z (conj z) = 0 := by
  have hEq : rayCocycle z (conj z) = if z.im = 0 ∧ z.re < 0 then 1 else 0 := rayCocycle_conj hz
  rw [hEq, ite_eq_right hNot]

private theorem rayCocycle_conj_of_re_pos {z : Canonical} (h : 0 < z.re) :
    rayCocycle z (conj z) = 0 :=
  rayCocycle_conj_of_not_negReal (fun h0 => by rw [h0] at h; exact h.2 (le_refl 0))
    (fun ⟨_, hlt⟩ => hlt.2 h.1)

/-- **Unconditional Exact 3D Discrete Stokes Identity on `T²_grid × {0, 1}`:**
with ZERO positivity or sector assumptions on any face, the Chern jump `C(top) - C(bot)` equals
the sum of 2-sphere voxel charges minus the negative-real branch-cut counts on the bottom, front,
and right faces. -/
theorem chern_diff_eq_sum_voxelCharge_exact {g : Grid} (cfgBot cfgTop : LinkConfig g)
    (linkZ : Fin g.nx → Fin g.ny → Canonical) (hZ : ∀ i j, linkZ i j ≠ 0) :
    discreteChern cfgTop - discreteChern cfgBot =
      g.gridSumInt (fun i j => (slabVoxel cfgBot cfgTop linkZ hZ i j).sphereBoxChern) -
      g.gridSumInt (fun i j =>
        rayCocycle (cfgBot.holonomy i j) (conj (cfgBot.holonomy i j)) +
        rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)
          (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)) +
        rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)
          (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight))) := by
  let wE : Canonical → Int := fun u => rayCocycle u (conj u)
  let nTop : Fin g.nx → Fin g.ny → Int := fun i j =>
    plaquetteCocycle (cfgTop.linkX i j) (cfgTop.linkY (g.nextX i) j)
      (conj (cfgTop.linkX i (g.nextY j))) (conj (cfgTop.linkY i j))
  let nBot : Fin g.nx → Fin g.ny → Int := fun i j =>
    plaquetteCocycle (cfgBot.linkX i j) (cfgBot.linkY (g.nextX i) j)
      (conj (cfgBot.linkX i (g.nextY j))) (conj (cfgBot.linkY i j))
  let nFront : Fin g.nx → Fin g.ny → Int := fun i j =>
    plaquetteCocycle (cfgBot.linkX i j) (linkZ (g.nextX i) j)
      (conj (cfgTop.linkX i j)) (conj (linkZ i j))
  let nSideY : Fin g.nx → Fin g.ny → Int := fun i j =>
    plaquetteCocycle (cfgBot.linkY i j) (linkZ i (g.nextY j))
      (conj (cfgTop.linkY i j)) (conj (linkZ i j))
  let hSideY : Fin g.nx → Fin g.ny → Canonical := fun i j =>
    cfgBot.linkY i j * linkZ i (g.nextY j) * conj (cfgTop.linkY i j) * conj (linkZ i j)
  have hWconj : ∀ u : Canonical, rayCocycle (conj u) (conj (conj u)) = wE u := fun u => by
    rw [conj_conj, rayCocycle_comm]
  have hRevBot : ∀ i j,
      plaquetteCocycle (cfgBot.linkY i j) (cfgBot.linkX i (g.nextY j))
        (conj (cfgBot.linkY (g.nextX i) j)) (conj (cfgBot.linkX i j)) =
      wE (cfgBot.linkX i j) + wE (cfgBot.linkY (g.nextX i) j) +
      wE (cfgBot.linkX i (g.nextY j)) + wE (cfgBot.linkY i j) - nBot i j -
      wE (cfgBot.holonomy i j) := by
    intro i j
    have h1 := plaquetteCocycle_add_rev (cfgBot.linkX i j) (cfgBot.linkY (g.nextX i) j)
      (conj (cfgBot.linkX i (g.nextY j))) (conj (cfgBot.linkY i j))
      (cfgBot.linkX_ne_zero i j) (cfgBot.linkY_ne_zero (g.nextX i) j)
      (conj_ne_zero (cfgBot.linkX_ne_zero i (g.nextY j)))
      (conj_ne_zero (cfgBot.linkY_ne_zero i j))
    have hHolEq : cfgBot.holonomy i j = cfgBot.linkX i j * cfgBot.linkY (g.nextX i) j *
        conj (cfgBot.linkX i (g.nextY j)) * conj (cfgBot.linkY i j) := rfl
    rw [hWconj, hWconj, conj_conj, conj_conj] at h1
    rw [hHolEq]
    dsimp only [nBot, wE] at h1 ⊢
    omega0
  have hRevBack : ∀ i j,
      plaquetteCocycle (linkZ i (g.nextY j)) (cfgTop.linkX i (g.nextY j))
        (conj (linkZ (g.nextX i) (g.nextY j))) (conj (cfgBot.linkX i (g.nextY j))) =
      wE (cfgBot.linkX i (g.nextY j)) + wE (linkZ (g.nextX i) (g.nextY j)) +
      wE (cfgTop.linkX i (g.nextY j)) + wE (linkZ i (g.nextY j)) - nFront i (g.nextY j) -
      wE ((slabVoxel cfgBot cfgTop linkZ hZ i (g.nextY j)).holFront) := by
    intro i j
    have h1 := plaquetteCocycle_add_rev (cfgBot.linkX i (g.nextY j)) (linkZ (g.nextX i) (g.nextY j))
      (conj (cfgTop.linkX i (g.nextY j))) (conj (linkZ i (g.nextY j)))
      (cfgBot.linkX_ne_zero i (g.nextY j)) (hZ (g.nextX i) (g.nextY j))
      (conj_ne_zero (cfgTop.linkX_ne_zero i (g.nextY j)))
      (conj_ne_zero (hZ i (g.nextY j)))
    rw [hWconj, hWconj, conj_conj, conj_conj] at h1
    dsimp only [nFront, wE, slabVoxel, CubeLinks.holFront,
      CubeLinks.bx0, CubeLinks.tx0, CubeLinks.z00, CubeLinks.z10] at h1 ⊢
    omega0
  have hRevLeft : ∀ i j,
      plaquetteCocycle (linkZ i j) (cfgTop.linkY i j)
        (conj (linkZ i (g.nextY j))) (conj (cfgBot.linkY i j)) =
      wE (cfgBot.linkY i j) + wE (linkZ i (g.nextY j)) +
      wE (cfgTop.linkY i j) + wE (linkZ i j) - nSideY i j - wE (hSideY i j) := by
    intro i j
    have h1 := plaquetteCocycle_add_rev (cfgBot.linkY i j) (linkZ i (g.nextY j))
      (conj (cfgTop.linkY i j)) (conj (linkZ i j))
      (cfgBot.linkY_ne_zero i j) (hZ i (g.nextY j))
      (conj_ne_zero (cfgTop.linkY_ne_zero i j)) (conj_ne_zero (hZ i j))
    rw [hWconj, hWconj, conj_conj, conj_conj] at h1
    dsimp only [nSideY, wE, hSideY] at h1 ⊢
    omega0
  have hVoxel : ∀ i j,
      (slabVoxel cfgBot cfgTop linkZ hZ i j).sphereBoxChern =
      ((wE (cfgTop.linkX i j) + wE (cfgTop.linkY (g.nextX i) j) - nTop i j) -
       (wE (cfgBot.linkX i (g.nextY j)) + wE (cfgBot.linkY i j) - nBot i j)) +
      (wE (linkZ (g.nextX i) j) - wE (linkZ i (g.nextY j))) +
      (nFront i (g.nextY j) - nFront i j) +
      (nSideY i j - nSideY (g.nextX i) j) +
      (wE (cfgBot.holonomy i j) +
       wE ((slabVoxel cfgBot cfgTop linkZ hZ i (g.nextY j)).holFront) +
       wE (hSideY i j)) := by
    intro i j
    unfold CubeLinks.sphereBoxChern
    change (wE (cfgBot.linkX i j) + wE (cfgBot.linkX i (g.nextY j)) +
        wE (cfgBot.linkY i j) + wE (cfgBot.linkY (g.nextX i) j) +
        wE (cfgTop.linkX i j) + wE (cfgTop.linkX i (g.nextY j)) +
        wE (cfgTop.linkY i j) + wE (cfgTop.linkY (g.nextX i) j) +
        wE (linkZ i j) + wE (linkZ (g.nextX i) j) +
        wE (linkZ (g.nextX i) (g.nextY j)) + wE (linkZ i (g.nextY j))) -
      (nTop i j +
        plaquetteCocycle (cfgBot.linkY i j) (cfgBot.linkX i (g.nextY j))
          (conj (cfgBot.linkY (g.nextX i) j)) (conj (cfgBot.linkX i j)) +
        nFront i j +
        plaquetteCocycle (linkZ i (g.nextY j)) (cfgTop.linkX i (g.nextY j))
          (conj (linkZ (g.nextX i) (g.nextY j))) (conj (cfgBot.linkX i (g.nextY j))) +
        nSideY (g.nextX i) j +
        plaquetteCocycle (linkZ i j) (cfgTop.linkY i j)
          (conj (linkZ i (g.nextY j))) (conj (cfgBot.linkY i j))) = _
    rw [hRevBot i j, hRevBack i j, hRevLeft i j]
    omega0
  rw [g.gridSumInt_congr hVoxel,
    g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add, g.gridSumInt_add,
    g.gridSumInt_add, g.gridSumInt_add,
    g.gridSumInt_sub, g.gridSumInt_sub, g.gridSumInt_sub, g.gridSumInt_sub,
    g.gridSumInt_sub, g.gridSumInt_sub]
  have hS1 : g.gridSumInt (fun i j => wE (linkZ (g.nextX i) j)) =
      g.gridSumInt (fun i j => wE (linkZ i j)) :=
    g.gridSumInt_shiftX (fun i j => wE (linkZ i j))
  have hS2 : g.gridSumInt (fun i j => wE (linkZ i (g.nextY j))) =
      g.gridSumInt (fun i j => wE (linkZ i j)) :=
    g.gridSumInt_shiftY (fun i j => wE (linkZ i j))
  have hS3 : g.gridSumInt (fun i j => nFront i (g.nextY j)) = g.gridSumInt nFront :=
    g.gridSumInt_shiftY nFront
  have hS4 : g.gridSumInt (fun i j => nSideY (g.nextX i) j) = g.gridSumInt nSideY :=
    g.gridSumInt_shiftX nSideY
  have hS5 : g.gridSumInt (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i (g.nextY j)).holFront)) =
      g.gridSumInt (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)) :=
    g.gridSumInt_shiftY (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront))
  have hS6 : g.gridSumInt (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)) =
      g.gridSumInt (fun i j => wE (hSideY i j)) := by
    have hEq : g.gridSumInt (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)) =
        g.gridSumInt (fun i j => wE (hSideY (g.nextX i) j)) := by
      apply g.gridSumInt_congr; intro i j; rfl
    rw [hEq, g.gridSumInt_shiftX (fun i j => wE (hSideY i j))]
  rw [hS1, hS2, hS3, hS4, hS5]
  have hTopEq : discreteChern cfgTop =
      g.gridSumInt (fun i j => wE (cfgTop.linkX i j) + wE (cfgTop.linkY (g.nextX i) j)) -
      g.gridSumInt nTop := by
    unfold discreteChern
    rw [g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_shiftX (fun i j => wE (cfgTop.linkY i j))]
    rfl
  have hBotEq : discreteChern cfgBot =
      g.gridSumInt (fun i j => wE (cfgBot.linkX i (g.nextY j)) + wE (cfgBot.linkY i j)) -
      g.gridSumInt nBot := by
    unfold discreteChern
    rw [g.gridSumInt_add, g.gridSumInt_add,
      g.gridSumInt_shiftY (fun i j => wE (cfgBot.linkX i j))]
    rfl
  have hCutSplit :
      g.gridSumInt (fun i j =>
        wE (cfgBot.holonomy i j) +
        wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront) +
        wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)) =
      g.gridSumInt (fun i j => wE (cfgBot.holonomy i j)) +
      g.gridSumInt (fun i j => wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)) +
      g.gridSumInt (fun i j => wE (hSideY i j)) := by
    rw [g.gridSumInt_add, g.gridSumInt_add, hS6]
  change discreteChern cfgTop - discreteChern cfgBot =
    _ - g.gridSumInt (fun i j =>
      wE (cfgBot.holonomy i j) +
      wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront) +
      wE ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight))
  rw [hTopEq, hBotEq, hCutSplit]
  omega0

/-- **3D Discrete Stokes Theorem on a periodic torus slab `T²_grid × {0, 1}`:**
whenever every bottom plaquette and every vertical side wall avoids the negative real ray
`(-∞, 0)` (strictly weaker than requiring `Re(h_f) > 0`), the Chern number jump
`C(top) - C(bot)` equals the exact integer sum of the closed 2-sphere boundary Chern numbers
`sphereBoxChern` over all 3D voxels `(i, j)`. -/
theorem chern_diff_eq_sum_voxelCharge {g : Grid} (cfgBot cfgTop : LinkConfig g)
    (linkZ : Fin g.nx → Fin g.ny → Canonical) (hZ : ∀ i j, linkZ i j ≠ 0)
    (hBotCut : ∀ i j, ¬((cfgBot.holonomy i j).im = 0 ∧ (cfgBot.holonomy i j).re < 0))
    (hFrontCut : ∀ i j,
      ¬(((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront).im = 0 ∧
        ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront).re < 0))
    (hRightCut : ∀ i j,
      ¬(((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight).im = 0 ∧
        ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight).re < 0)) :
    discreteChern cfgTop - discreteChern cfgBot =
      g.gridSumInt (fun i j => (slabVoxel cfgBot cfgTop linkZ hZ i j).sphereBoxChern) := by
  have hExact := chern_diff_eq_sum_voxelCharge_exact cfgBot cfgTop linkZ hZ
  have hZero : g.gridSumInt (fun i j =>
      rayCocycle (cfgBot.holonomy i j) (conj (cfgBot.holonomy i j)) +
      rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)
        (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)) +
      rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)
        (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight))) = 0 := by
    have hPt : ∀ i j,
        rayCocycle (cfgBot.holonomy i j) (conj (cfgBot.holonomy i j)) +
        rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)
          (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront)) +
        rayCocycle ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)
          (conj ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight)) = 0 := by
      intro i j
      have hFne : (slabVoxel cfgBot cfgTop linkZ hZ i j).holFront ≠ 0 :=
        mul_ne_zero_direct (mul_ne_zero_direct (mul_ne_zero_direct
          (cfgBot.linkX_ne_zero i j) (hZ (g.nextX i) j))
          (conj_ne_zero (cfgTop.linkX_ne_zero i j))) (conj_ne_zero (hZ i j))
      have hRne : (slabVoxel cfgBot cfgTop linkZ hZ i j).holRight ≠ 0 :=
        mul_ne_zero_direct (mul_ne_zero_direct (mul_ne_zero_direct
          (cfgBot.linkY_ne_zero (g.nextX i) j) (hZ (g.nextX i) (g.nextY j)))
          (conj_ne_zero (cfgTop.linkY_ne_zero (g.nextX i) j))) (conj_ne_zero (hZ (g.nextX i) j))
      rw [rayCocycle_conj_of_not_negReal (cfgBot.holonomy_ne_zero i j) (hBotCut i j),
          rayCocycle_conj_of_not_negReal hFne (hFrontCut i j),
          rayCocycle_conj_of_not_negReal hRne (hRightCut i j)]
      rfl
    rw [g.gridSumInt_congr hPt]
    unfold Grid.gridSumInt
    rw [finSumInt_congr (fun _ => finSumInt_zero), finSumInt_zero]
  rw [hZero] at hExact
  omega0

/-- Right-half-plane specialization of `chern_diff_eq_sum_voxelCharge`. -/
theorem chern_diff_eq_sum_voxelCharge_of_re_pos {g : Grid} (cfgBot cfgTop : LinkConfig g)
    (linkZ : Fin g.nx → Fin g.ny → Canonical) (hZ : ∀ i j, linkZ i j ≠ 0)
    (hBotPos : ∀ i j, 0 < (cfgBot.holonomy i j).re)
    (hFrontPos : ∀ i j, 0 < ((slabVoxel cfgBot cfgTop linkZ hZ i j).holFront).re)
    (hRightPos : ∀ i j, 0 < ((slabVoxel cfgBot cfgTop linkZ hZ i j).holRight).re) :
    discreteChern cfgTop - discreteChern cfgBot =
      g.gridSumInt (fun i j => (slabVoxel cfgBot cfgTop linkZ hZ i j).sphereBoxChern) :=
  chern_diff_eq_sum_voxelCharge cfgBot cfgTop linkZ hZ
    (fun i j ⟨_, hlt⟩ => hlt.2 (hBotPos i j).1)
    (fun i j ⟨_, hlt⟩ => hlt.2 (hFrontPos i j).1)
    (fun i j ⟨_, hlt⟩ => hlt.2 (hRightPos i j).1)

/-! ## Rational half-sector vanishing of `sphereBoxChern` on gapped voxels -/

/-- Rational half-sector predicate `Re z > 0 ∧ 2 |Im z| ≤ Re z` (`|Arg z| ≤ arctan(1/2) < 26.6°`).
Six face holonomies in `InHalfSector` have total angle `< 160° < 180°`, forcing `sphereBoxChern = 0`. -/
@[expose] def InHalfSector (z : Canonical) : Prop :=
  0 < z.re ∧ -(z.re) ≤ 2 * z.im ∧ 2 * z.im ≤ z.re

private theorem halfSector_prod_bound {a b : Canonical} (ha : InHalfSector a) (hb : InHalfSector b) :
    (2 * a.im) * (2 * b.im) ≤ a.re * b.re := by
  cases le_total 0 (2 * a.im) with
  | inl ha0 =>
      cases le_total 0 (2 * b.im) with
      | inl hb0 => exact mul_le_mul_direct ha.2.2 hb.2.2 hb0 ha.1.1
      | inr hb0 =>
          have h := mul_le_mul_of_nonneg_left_direct hb0 ha0
          rw [mul_zero] at h; exact h.trans (mul_pos_direct ha.1 hb.1).1
  | inr ha0 =>
      cases le_total 0 (2 * b.im) with
      | inl hb0 =>
          have h := mul_le_mul_of_nonneg_right_direct ha0 hb0
          rw [zero_mul] at h; exact h.trans (mul_pos_direct ha.1 hb.1).1
      | inr hb0 =>
          have haN : -(2 * a.im) ≤ a.re := by
            have h := neg_le_neg_direct ha.2.1; have hr : -(-a.re) = a.re := by ring0
            rw [hr] at h; exact h
          have hbN : -(2 * b.im) ≤ b.re := by
            have h := neg_le_neg_direct hb.2.1; have hr : -(-b.re) = b.re := by ring0
            rw [hr] at h; exact h
          have hbN0 : 0 ≤ -(2 * b.im) := by
            have h := neg_le_neg_direct hb0; have hr : -(0 : Rational) = 0 := by ring0
            rw [hr] at h; exact h
          have hm := mul_le_mul_direct haN hbN hbN0 ha.1.1
          have heq : -(2 * a.im) * -(2 * b.im) = (2 * a.im) * (2 * b.im) := by ring0
          rw [heq] at hm; exact hm

private theorem halfSector_triple_re_pos {a b c : Canonical}
    (ha : InHalfSector a) (hb : InHalfSector b) (hc : InHalfSector c) :
    0 < (a * b).re ∧ 0 < (a * b * c).re := by
  have hProd := halfSector_prod_bound ha hb
  have hDiff : 0 ≤ a.re * b.re - (2 * a.im) * (2 * b.im) := by
    have h := add_le_add_right_direct hProd (-((2 * a.im) * (2 * b.im)))
    have hL : (2 * a.im) * (2 * b.im) + -((2 * a.im) * (2 * b.im)) = 0 := by ring0
    have hR : a.re * b.re + -((2 * a.im) * (2 * b.im)) = a.re * b.re - (2 * a.im) * (2 * b.im) := by
      ring0
    rw [hL, hR] at h; exact h
  have habRe : 0 < (a * b).re := by
    have h1 : 4 * (a.re * b.re - a.im * b.im) =
        3 * (a.re * b.re) + (a.re * b.re - (2 * a.im) * (2 * b.im)) := by ring0
    have hPos4 : 0 < 4 * (a.re * b.re - a.im * b.im) := by
      rw [h1]
      exact add_pos_of_pos_of_nonneg_direct
        (mul_pos_direct (by decide +kernel) (mul_pos_direct ha.1 hb.1)) hDiff
    have hlt : 0 * 4 < (a.re * b.re - a.im * b.im) * 4 := by
      rw [zero_mul, mul_comm]; exact hPos4
    exact lt_of_mul_lt_mul_right_direct hlt (by decide +kernel)
  have hab3 : 3 * (a.re * b.re) ≤ 4 * (a * b).re := by
    have hadd := add_le_add_right_direct hDiff (3 * (a.re * b.re))
    have hL : (0 : Rational) + 3 * (a.re * b.re) = 3 * (a.re * b.re) := by ring0
    have hR : a.re * b.re - (2 * a.im) * (2 * b.im) + 3 * (a.re * b.re) =
        4 * (a.re * b.re - a.im * b.im) := by ring0
    rw [hL, hR] at hadd; exact hadd
  have habImHi : (a * b).im ≤ a.re * b.re := by
    have h1 := mul_le_mul_of_nonneg_left_direct hb.2.2 ha.1.1
    have h2 := mul_le_mul_of_nonneg_right_direct ha.2.2 hb.1.1
    have hSum := add_le_add_direct h1 h2
    have hL : a.re * (2 * b.im) + (2 * a.im) * b.re = (a.re * b.im + a.im * b.re) * 2 := by ring0
    have hR : a.re * b.re + a.re * b.re = (a.re * b.re) * 2 := by ring0
    rw [hL, hR] at hSum
    exact le_of_mul_le_mul_right_direct hSum (by decide +kernel)
  have habImLo : -(a.re * b.re) ≤ (a * b).im := by
    have h1 := mul_le_mul_of_nonneg_left_direct hb.2.1 ha.1.1
    have h2 := mul_le_mul_of_nonneg_right_direct ha.2.1 hb.1.1
    have hSum := add_le_add_direct h1 h2
    have hL : a.re * (-b.re) + (-a.re) * b.re = (-(a.re * b.re)) * 2 := by ring0
    have hR : a.re * (2 * b.im) + (2 * a.im) * b.re = (a.re * b.im + a.im * b.re) * 2 := by ring0
    rw [hL, hR] at hSum
    exact le_of_mul_le_mul_right_direct hSum (by decide +kernel)
  have hImC : (a * b).im * (2 * c.im) ≤ a.re * b.re * c.re := by
    cases le_total 0 (a * b).im with
    | inl h0 =>
        cases le_total 0 (2 * c.im) with
        | inl hc0 => exact mul_le_mul_direct habImHi hc.2.2 hc0 (mul_pos_direct ha.1 hb.1).1
        | inr hc0 =>
            have h := mul_le_mul_of_nonneg_left_direct hc0 h0
            rw [mul_zero] at h; exact h.trans (mul_pos_direct (mul_pos_direct ha.1 hb.1) hc.1).1
    | inr h0 =>
        cases le_total 0 (2 * c.im) with
        | inl hc0 =>
            have h := mul_le_mul_of_nonneg_right_direct h0 hc0
            rw [zero_mul] at h; exact h.trans (mul_pos_direct (mul_pos_direct ha.1 hb.1) hc.1).1
        | inr hc0 =>
            have hN1 : -((a * b).im) ≤ a.re * b.re := by
              have h := neg_le_neg_direct habImLo
              have hr : -(-(a.re * b.re)) = a.re * b.re := by ring0
              rw [hr] at h; exact h
            have hN2 : -(2 * c.im) ≤ c.re := by
              have h := neg_le_neg_direct hc.2.1
              have hr : -(-c.re) = c.re := by ring0
              rw [hr] at h; exact h
            have hN20 : 0 ≤ -(2 * c.im) := by
              have h := neg_le_neg_direct hc0
              have hr : -(0 : Rational) = 0 := by ring0
              rw [hr] at h; exact h
            have hm := mul_le_mul_direct hN1 hN2 hN20 (mul_pos_direct ha.1 hb.1).1
            have heq : -((a * b).im) * -(2 * c.im) = (a * b).im * (2 * c.im) := by ring0
            rw [heq] at hm; exact hm
  have hTerm1 := mul_le_mul_of_nonneg_right_direct hab3 hc.1.1
  have hTerm2 : -(2 * (a.re * b.re * c.re)) ≤ -(2 * ((a * b).im * (2 * c.im))) :=
    neg_le_neg_direct (mul_le_mul_of_nonneg_left_direct hImC (by decide +kernel))
  have hComb := add_le_add_direct hTerm1 hTerm2
  have hL : 3 * (a.re * b.re) * c.re + -(2 * (a.re * b.re * c.re)) = a.re * b.re * c.re := by ring0
  have hR : 4 * (a * b).re * c.re + -(2 * ((a * b).im * (2 * c.im))) =
      ((a * b).re * c.re - (a * b).im * c.im) * 4 := by ring0
  rw [hL, hR] at hComb
  have hPos : 0 * 4 < ((a * b).re * c.re - (a * b).im * c.im) * 4 := by
    rw [zero_mul]
    exact (mul_pos_direct (mul_pos_direct ha.1 hb.1) hc.1).trans_le hComb
  exact ⟨habRe, lt_of_mul_lt_mul_right_direct hPos (by decide +kernel)⟩

/-! ### List cocycle helpers for the 6-face cube identity -/

private def lprod : List Canonical → Canonical
  | [] => 1
  | [x] => x
  | x :: xs => x * lprod xs

private def lc : List Canonical → Int
  | [] => 0
  | [_] => 0
  | x :: xs => rayCocycle x (lprod xs) + lc xs

private theorem lprod_ne : ∀ (L : List Canonical), (∀ x ∈ L, x ≠ 0) → lprod L ≠ 0
  | [], _ => by decide +kernel
  | [x], h => h x (List.Mem.head _)
  | x :: y :: ys, h =>
      mul_ne_zero_direct (h x (List.Mem.head _))
        (lprod_ne (y :: ys) (fun z hz => h z (List.Mem.tail _ hz)))

private theorem lc_append : ∀ (L₁ L₂ : List Canonical), L₁ ≠ [] → L₂ ≠ [] →
    (∀ x ∈ L₁, x ≠ 0) → (∀ y ∈ L₂, y ≠ 0) →
    lprod (L₁ ++ L₂) = lprod L₁ * lprod L₂ ∧
    lc (L₁ ++ L₂) = lc L₁ + lc L₂ + rayCocycle (lprod L₁) (lprod L₂)
  | [], _, h1, _, _, _ => False.elim (h1 rfl)
  | [x], L₂, _, h2, _, _ => by
      cases L₂ with
      | nil => exact False.elim (h2 rfl)
      | cons y ys =>
          refine ⟨rfl, ?_⟩
          change rayCocycle x (lprod (y :: ys)) + lc (y :: ys) =
            0 + lc (y :: ys) + rayCocycle x (lprod (y :: ys))
          omega0
  | x :: x' :: xs', L₂, _, h2, hnz1, hnz2 => by
      have ⟨hp, hlc⟩ := lc_append (x' :: xs') L₂ (by intro h; cases h) h2
        (fun z hz => hnz1 z (List.Mem.tail _ hz)) hnz2
      have hL1ne : lprod (x' :: xs') ≠ 0 := lprod_ne _ (fun z hz => hnz1 z (List.Mem.tail _ hz))
      have hL2ne : lprod L₂ ≠ 0 := lprod_ne _ hnz2
      have hxNe : x ≠ 0 := hnz1 x (List.Mem.head _)
      have hpFull : lprod ((x :: x' :: xs') ++ L₂) = lprod (x :: x' :: xs') * lprod L₂ := by
        change x * lprod ((x' :: xs') ++ L₂) = (x * lprod (x' :: xs')) * lprod L₂
        rw [hp]; ring0
      refine ⟨hpFull, ?_⟩
      change rayCocycle x (lprod ((x' :: xs') ++ L₂)) + lc ((x' :: xs') ++ L₂) =
        (rayCocycle x (lprod (x' :: xs')) + lc (x' :: xs')) + lc L₂ +
        rayCocycle (x * lprod (x' :: xs')) (lprod L₂)
      rw [hp, hlc]
      have hAssoc := rayCocycle_assoc hxNe hL1ne hL2ne
      omega0

private theorem lc_swap (x y : Canonical) (L : List Canonical) (hx : x ≠ 0) (hy : y ≠ 0)
    (hL : ∀ z ∈ L, z ≠ 0) :
    lprod (x :: y :: L) = lprod (y :: x :: L) ∧ lc (x :: y :: L) = lc (y :: x :: L) := by
  cases L with
  | nil =>
      refine ⟨by change x * y = y * x; ring0, ?_⟩
      change rayCocycle x y + 0 = rayCocycle y x + 0
      rw [rayCocycle_comm]
  | cons z zs =>
      have hZne : lprod (z :: zs) ≠ 0 := lprod_ne _ hL
      refine ⟨by change x * (y * lprod (z :: zs)) = y * (x * lprod (z :: zs)); ring0, ?_⟩
      change rayCocycle x (y * lprod (z :: zs)) + (rayCocycle y (lprod (z :: zs)) + lc (z :: zs)) =
        rayCocycle y (x * lprod (z :: zs)) + (rayCocycle x (lprod (z :: zs)) + lc (z :: zs))
      have hA1 := rayCocycle_assoc hx hy hZne
      have hA2 := rayCocycle_assoc hy hx hZne
      have hC := rayCocycle_comm x y
      have hMulC : x * y = y * x := by ring0
      rw [hMulC] at hA1
      omega0

private theorem lc_cancel_pair (u : Canonical) (L : List Canonical) (hne : L ≠ []) (hu : u ≠ 0)
    (hL : ∀ z ∈ L, z ≠ 0) :
    lc (u :: conj u :: L) = rayCocycle u (conj u) + lc L := by
  cases L with
  | nil => exact False.elim (hne rfl)
  | cons z zs =>
      have hZne : lprod (z :: zs) ≠ 0 := lprod_ne _ hL
      have hcu : conj u ≠ 0 := conj_ne_zero hu
      change rayCocycle u (conj u * lprod (z :: zs)) +
          (rayCocycle (conj u) (lprod (z :: zs)) + lc (z :: zs)) =
        rayCocycle u (conj u) + lc (z :: zs)
      have hA := rayCocycle_assoc hu hcu hZne
      have hDrop : rayCocycle (u * conj u) (lprod (z :: zs)) = 0 := by
        rw [rayCocycle_comm]
        exact rayCocycle_mul_conj_right_zero (lprod (z :: zs)) u hu
      omega0

private theorem mem_append_elim {z : Canonical} :
    ∀ {A B : List Canonical}, z ∈ A ++ B → z ∈ A ∨ z ∈ B
  | [], _, h => Or.inr h
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ h =>
      match mem_append_elim h with
      | Or.inl hA => Or.inl (List.Mem.tail _ hA)
      | Or.inr hB => Or.inr hB

private theorem lc_move_front (x : Canonical) : ∀ (L₁ L₂ : List Canonical),
    x ≠ 0 → (∀ z ∈ L₁, z ≠ 0) → (∀ z ∈ L₂, z ≠ 0) →
    lprod (L₁ ++ x :: L₂) = lprod (x :: (L₁ ++ L₂)) ∧
    lc (L₁ ++ x :: L₂) = lc (x :: (L₁ ++ L₂))
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | a :: as, L₂, hx, h1, h2 => by
      have ha : a ≠ 0 := h1 a (List.Mem.head _)
      have ⟨hp, hlc⟩ := lc_move_front x as L₂ hx (fun z hz => h1 z (List.Mem.tail _ hz)) h2
      have hnz : ∀ z ∈ as ++ L₂, z ≠ 0 := fun z hz =>
        match mem_append_elim hz with
        | Or.inl h => h1 z (List.Mem.tail _ h)
        | Or.inr h => h2 z h
      have ⟨hp2, hlc2⟩ := lc_swap a x (as ++ L₂) ha hx hnz
      have hConsNe : ∀ (ys : List Canonical), ys ≠ [] →
          lprod (a :: ys) = a * lprod ys ∧ lc (a :: ys) = rayCocycle a (lprod ys) + lc ys := by
        intro ys hys; cases ys with | nil => exact False.elim (hys rfl) | cons _ _ => exact ⟨rfl, rfl⟩
      have hApp1Ne : as ++ x :: L₂ ≠ [] := by intro h; cases as <;> cases h
      have hApp2Ne : x :: (as ++ L₂) ≠ [] := by intro h; cases h
      have ⟨hp1, hlc1⟩ := hConsNe (as ++ x :: L₂) hApp1Ne
      have ⟨hp1', hlc1'⟩ := hConsNe (x :: (as ++ L₂)) hApp2Ne
      refine ⟨?_, ?_⟩
      · change lprod (a :: (as ++ x :: L₂)) = _
        rw [hp1, hp, ← hp1']; exact hp2
      · change lc (a :: (as ++ x :: L₂)) = _
        rw [hlc1, hp, hlc, ← hlc1']; exact hlc2

private theorem lc_peel (u : Canonical) (A B : List Canonical) (hne : A ++ B ≠ []) (hu : u ≠ 0)
    (hA : ∀ z ∈ A, z ≠ 0) (hB : ∀ z ∈ B, z ≠ 0) :
    lc (u :: (A ++ conj u :: B)) = rayCocycle u (conj u) + lc (A ++ B) := by
  have ⟨hp, hlc⟩ := lc_move_front (conj u) A B (conj_ne_zero hu) hA hB
  have hApp1Ne : A ++ conj u :: B ≠ [] := by intro h; cases A <;> cases h
  have hStep : lc (u :: (A ++ conj u :: B)) = lc (u :: conj u :: (A ++ B)) := by
    cases hcas : A ++ conj u :: B with
    | nil => exact False.elim (hApp1Ne hcas)
    | cons y ys =>
        change rayCocycle u (lprod (y :: ys)) + lc (y :: ys) =
          rayCocycle u (lprod (conj u :: (A ++ B))) + lc (conj u :: (A ++ B))
        rw [← hcas, hp, hlc]
  rw [hStep]
  exact lc_cancel_pair u (A ++ B) hne hu
    (fun z hz => match mem_append_elim hz with | Or.inl h => hA z h | Or.inr h => hB z h)

private theorem lc_peel_flip (u : Canonical) (A B : List Canonical) (hne : A ++ B ≠ []) (hu : u ≠ 0)
    (hA : ∀ z ∈ A, z ≠ 0) (hB : ∀ z ∈ B, z ≠ 0) :
    lc (conj u :: (A ++ u :: B)) = rayCocycle u (conj u) + lc (A ++ B) := by
  have h1 := lc_peel (conj u) A B hne (conj_ne_zero hu) hA hB
  rw [conj_conj] at h1
  rw [h1, rayCocycle_comm]

private theorem lc_four (a b d e : Canonical) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    lprod [a, b, d, e] = a * b * d * e ∧ lc [a, b, d, e] = plaquetteCocycle a b d e := by
  have hde : d * e ≠ 0 := mul_ne_zero_direct hd he
  have hab : a * b ≠ 0 := mul_ne_zero_direct ha hb
  refine ⟨by change a * (b * (d * e)) = a * b * d * e; ring0, ?_⟩
  change rayCocycle a (b * (d * e)) + (rayCocycle b (d * e) + (rayCocycle d e + 0)) =
    rayCocycle a b + rayCocycle (a * b) d + rayCocycle (a * b * d) e
  have h1 := rayCocycle_assoc ha hb hde
  have h2 := rayCocycle_assoc hab hd he
  omega0

/-- Exact reduction of `sphereBoxChern` to a 5-term cocycle sum on the 6 outward face holonomies! -/
theorem sphereBoxChern_eq_face_cocycles (c : CubeLinks) :
    c.sphereBoxChern =
      rayCocycle c.holTop c.holBot +
      rayCocycle (c.holTop * c.holBot) c.holFront +
      rayCocycle c.holBack c.holRight +
      rayCocycle (c.holBack * c.holRight) c.holLeft +
      rayCocycle (c.holTop * c.holBot * c.holFront) (c.holBack * c.holRight * c.holLeft) := by
  let fTop := [c.tx0, c.ty1, conj c.tx1, conj c.ty0]
  let fBot := [c.by0, c.bx1, conj c.by1, conj c.bx0]
  let fFront := [c.bx0, c.z10, conj c.tx0, conj c.z00]
  let fBack := [c.z01, c.tx1, conj c.z11, conj c.bx1]
  let fRight := [c.by1, c.z11, conj c.ty1, conj c.z10]
  let fLeft := [c.z00, c.ty0, conj c.z01, conj c.by0]
  have hNzApp : ∀ {A B : List Canonical}, (∀ z ∈ A, z ≠ 0) → (∀ z ∈ B, z ≠ 0) →
      ∀ z ∈ A ++ B, z ≠ 0 := fun hA hB z hz =>
    match mem_append_elim hz with | Or.inl h => hA z h | Or.inr h => hB z h
  have hNzCons : ∀ {x : Canonical} {L : List Canonical}, x ≠ 0 → (∀ z ∈ L, z ≠ 0) →
      ∀ z ∈ x :: L, z ≠ 0 := fun hx hL z hz =>
    match hz with | List.Mem.head _ => hx | List.Mem.tail _ h => hL z h
  have hNzNil : ∀ z ∈ ([] : List Canonical), z ≠ 0 := fun _ hz => by cases hz
  have hT := lc_four c.tx0 c.ty1 (conj c.tx1) (conj c.ty0)
    c.tx0_ne c.ty1_ne (conj_ne_zero c.tx1_ne) (conj_ne_zero c.ty0_ne)
  have hB := lc_four c.by0 c.bx1 (conj c.by1) (conj c.bx0)
    c.by0_ne c.bx1_ne (conj_ne_zero c.by1_ne) (conj_ne_zero c.bx0_ne)
  have hF := lc_four c.bx0 c.z10 (conj c.tx0) (conj c.z00)
    c.bx0_ne c.z10_ne (conj_ne_zero c.tx0_ne) (conj_ne_zero c.z00_ne)
  have hBk := lc_four c.z01 c.tx1 (conj c.z11) (conj c.bx1)
    c.z01_ne c.tx1_ne (conj_ne_zero c.z11_ne) (conj_ne_zero c.bx1_ne)
  have hR := lc_four c.by1 c.z11 (conj c.ty1) (conj c.z10)
    c.by1_ne c.z11_ne (conj_ne_zero c.ty1_ne) (conj_ne_zero c.z10_ne)
  have hL := lc_four c.z00 c.ty0 (conj c.z01) (conj c.by0)
    c.z00_ne c.ty0_ne (conj_ne_zero c.z01_ne) (conj_ne_zero c.by0_ne)
  have hFT : ∀ z ∈ fTop, z ≠ 0 :=
    hNzCons c.tx0_ne (hNzCons c.ty1_ne (hNzCons (conj_ne_zero c.tx1_ne) (hNzCons (conj_ne_zero c.ty0_ne) hNzNil)))
  have hFB : ∀ z ∈ fBot, z ≠ 0 :=
    hNzCons c.by0_ne (hNzCons c.bx1_ne (hNzCons (conj_ne_zero c.by1_ne) (hNzCons (conj_ne_zero c.bx0_ne) hNzNil)))
  have hFF : ∀ z ∈ fFront, z ≠ 0 :=
    hNzCons c.bx0_ne (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.tx0_ne) (hNzCons (conj_ne_zero c.z00_ne) hNzNil)))
  have hFBk : ∀ z ∈ fBack, z ≠ 0 :=
    hNzCons c.z01_ne (hNzCons c.tx1_ne (hNzCons (conj_ne_zero c.z11_ne) (hNzCons (conj_ne_zero c.bx1_ne) hNzNil)))
  have hFR : ∀ z ∈ fRight, z ≠ 0 :=
    hNzCons c.by1_ne (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.ty1_ne) (hNzCons (conj_ne_zero c.z10_ne) hNzNil)))
  have hFL : ∀ z ∈ fLeft, z ≠ 0 :=
    hNzCons c.z00_ne (hNzCons c.ty0_ne (hNzCons (conj_ne_zero c.z01_ne) (hNzCons (conj_ne_zero c.by0_ne) hNzNil)))
  have hTB := lc_append fTop fBot (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hFT hFB
  have hTBF := lc_append (fTop ++ fBot) fFront (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (hNzApp hFT hFB) hFF
  have hBkR := lc_append fBack fRight (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hFBk hFR
  have hBkRL := lc_append (fBack ++ fRight) fLeft (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (hNzApp hFBk hFR) hFL
  have hAll := lc_append ((fTop ++ fBot) ++ fFront) ((fBack ++ fRight) ++ fLeft)
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (hNzApp (hNzApp hFT hFB) hFF) (hNzApp (hNzApp hFBk hFR) hFL)
  have hExpA : lc (((fTop ++ fBot) ++ fFront) ++ ((fBack ++ fRight) ++ fLeft)) =
      (plaquetteCocycle c.tx0 c.ty1 (conj c.tx1) (conj c.ty0) +
       plaquetteCocycle c.by0 c.bx1 (conj c.by1) (conj c.bx0) +
       plaquetteCocycle c.bx0 c.z10 (conj c.tx0) (conj c.z00) +
       plaquetteCocycle c.z01 c.tx1 (conj c.z11) (conj c.bx1) +
       plaquetteCocycle c.by1 c.z11 (conj c.ty1) (conj c.z10) +
       plaquetteCocycle c.z00 c.ty0 (conj c.z01) (conj c.by0)) +
      (rayCocycle c.holTop c.holBot +
       rayCocycle (c.holTop * c.holBot) c.holFront +
       rayCocycle c.holBack c.holRight +
       rayCocycle (c.holBack * c.holRight) c.holLeft +
       rayCocycle (c.holTop * c.holBot * c.holFront) (c.holBack * c.holRight * c.holLeft)) := by
    rw [hAll.2, hTBF.2, hTB.2, hBkRL.2, hBkR.2, hTBF.1, hTB.1, hBkRL.1, hBkR.1,
      hT.1, hT.2, hB.1, hB.2, hF.1, hF.2, hBk.1, hBk.2, hR.1, hR.2, hL.1, hL.2]
    unfold CubeLinks.holTop CubeLinks.holBot CubeLinks.holFront CubeLinks.holBack
      CubeLinks.holRight CubeLinks.holLeft
    omega0
  have hListEq : (((fTop ++ fBot) ++ fFront) ++ ((fBack ++ fRight) ++ fLeft)) =
      [c.tx0, c.ty1, conj c.tx1, conj c.ty0,
       c.by0, c.bx1, conj c.by1, conj c.bx0,
       c.bx0, c.z10, conj c.tx0, conj c.z00,
       c.z01, c.tx1, conj c.z11, conj c.bx1,
       c.by1, c.z11, conj c.ty1, conj c.z10,
       c.z00, c.ty0, conj c.z01, conj c.by0] := rfl
  have hExpB : lc (((fTop ++ fBot) ++ fFront) ++ ((fBack ++ fRight) ++ fLeft)) =
      rayCocycle c.bx0 (conj c.bx0) + rayCocycle c.bx1 (conj c.bx1) +
      rayCocycle c.by0 (conj c.by0) + rayCocycle c.by1 (conj c.by1) +
      rayCocycle c.tx0 (conj c.tx0) + rayCocycle c.tx1 (conj c.tx1) +
      rayCocycle c.ty0 (conj c.ty0) + rayCocycle c.ty1 (conj c.ty1) +
      rayCocycle c.z00 (conj c.z00) + rayCocycle c.z10 (conj c.z10) +
      rayCocycle c.z11 (conj c.z11) + rayCocycle c.z01 (conj c.z01) := by
    rw [hListEq]
    have h1 := lc_peel c.tx0
      [c.ty1, conj c.tx1, conj c.ty0, c.by0, c.bx1, conj c.by1, conj c.bx0, c.bx0, c.z10]
      [conj c.z00, c.z01, c.tx1, conj c.z11, conj c.bx1, c.by1, c.z11,
       conj c.ty1, conj c.z10, c.z00, c.ty0, conj c.z01, conj c.by0]
      (by intro h; cases h) c.tx0_ne
      (hNzCons c.ty1_ne (hNzCons (conj_ne_zero c.tx1_ne) (hNzCons (conj_ne_zero c.ty0_ne)
        (hNzCons c.by0_ne (hNzCons c.bx1_ne (hNzCons (conj_ne_zero c.by1_ne)
          (hNzCons (conj_ne_zero c.bx0_ne) (hNzCons c.bx0_ne (hNzCons c.z10_ne hNzNil)))))))))
      (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne (hNzCons c.tx1_ne
        (hNzCons (conj_ne_zero c.z11_ne) (hNzCons (conj_ne_zero c.bx1_ne) (hNzCons c.by1_ne
          (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.ty1_ne) (hNzCons (conj_ne_zero c.z10_ne)
            (hNzCons c.z00_ne (hNzCons c.ty0_ne (hNzCons (conj_ne_zero c.z01_ne)
              (hNzCons (conj_ne_zero c.by0_ne) hNzNil)))))))))))))
    have h2 := lc_peel c.ty1
      [conj c.tx1, conj c.ty0, c.by0, c.bx1, conj c.by1, conj c.bx0, c.bx0, c.z10,
       conj c.z00, c.z01, c.tx1, conj c.z11, conj c.bx1, c.by1, c.z11]
      [conj c.z10, c.z00, c.ty0, conj c.z01, conj c.by0]
      (by intro h; cases h) c.ty1_ne
      (hNzCons (conj_ne_zero c.tx1_ne) (hNzCons (conj_ne_zero c.ty0_ne) (hNzCons c.by0_ne
        (hNzCons c.bx1_ne (hNzCons (conj_ne_zero c.by1_ne) (hNzCons (conj_ne_zero c.bx0_ne)
          (hNzCons c.bx0_ne (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne
            (hNzCons c.tx1_ne (hNzCons (conj_ne_zero c.z11_ne) (hNzCons (conj_ne_zero c.bx1_ne)
              (hNzCons c.by1_ne (hNzCons c.z11_ne hNzNil)))))))))))))))
      (hNzCons (conj_ne_zero c.z10_ne) (hNzCons c.z00_ne (hNzCons c.ty0_ne
        (hNzCons (conj_ne_zero c.z01_ne) (hNzCons (conj_ne_zero c.by0_ne) hNzNil)))))
    have h3 := lc_peel_flip c.tx1
      [conj c.ty0, c.by0, c.bx1, conj c.by1, conj c.bx0, c.bx0, c.z10, conj c.z00, c.z01]
      [conj c.z11, conj c.bx1, c.by1, c.z11, conj c.z10, c.z00, c.ty0, conj c.z01, conj c.by0]
      (by intro h; cases h) c.tx1_ne
      (hNzCons (conj_ne_zero c.ty0_ne) (hNzCons c.by0_ne (hNzCons c.bx1_ne
        (hNzCons (conj_ne_zero c.by1_ne) (hNzCons (conj_ne_zero c.bx0_ne) (hNzCons c.bx0_ne
          (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne hNzNil)))))))))
      (hNzCons (conj_ne_zero c.z11_ne) (hNzCons (conj_ne_zero c.bx1_ne) (hNzCons c.by1_ne
        (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.z10_ne) (hNzCons c.z00_ne
          (hNzCons c.ty0_ne (hNzCons (conj_ne_zero c.z01_ne) (hNzCons (conj_ne_zero c.by0_ne) hNzNil)))))))))
    have h4 := lc_peel_flip c.ty0
      [c.by0, c.bx1, conj c.by1, conj c.bx0, c.bx0, c.z10, conj c.z00,
       c.z01, conj c.z11, conj c.bx1, c.by1, c.z11, conj c.z10, c.z00]
      [conj c.z01, conj c.by0]
      (by intro h; cases h) c.ty0_ne
      (hNzCons c.by0_ne (hNzCons c.bx1_ne (hNzCons (conj_ne_zero c.by1_ne)
        (hNzCons (conj_ne_zero c.bx0_ne) (hNzCons c.bx0_ne (hNzCons c.z10_ne
          (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne (hNzCons (conj_ne_zero c.z11_ne)
            (hNzCons (conj_ne_zero c.bx1_ne) (hNzCons c.by1_ne (hNzCons c.z11_ne
              (hNzCons (conj_ne_zero c.z10_ne) (hNzCons c.z00_ne hNzNil))))))))))))))
      (hNzCons (conj_ne_zero c.z01_ne) (hNzCons (conj_ne_zero c.by0_ne) hNzNil))
    have h5 := lc_peel c.by0
      [c.bx1, conj c.by1, conj c.bx0, c.bx0, c.z10, conj c.z00, c.z01,
       conj c.z11, conj c.bx1, c.by1, c.z11, conj c.z10, c.z00, conj c.z01]
      []
      (by intro h; cases h) c.by0_ne
      (hNzCons c.bx1_ne (hNzCons (conj_ne_zero c.by1_ne) (hNzCons (conj_ne_zero c.bx0_ne)
        (hNzCons c.bx0_ne (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne
          (hNzCons (conj_ne_zero c.z11_ne) (hNzCons (conj_ne_zero c.bx1_ne) (hNzCons c.by1_ne
            (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.z10_ne) (hNzCons c.z00_ne
              (hNzCons (conj_ne_zero c.z01_ne) hNzNil))))))))))))))
      hNzNil
    have h6 := lc_peel c.bx1
      [conj c.by1, conj c.bx0, c.bx0, c.z10, conj c.z00, c.z01, conj c.z11]
      [c.by1, c.z11, conj c.z10, c.z00, conj c.z01]
      (by intro h; cases h) c.bx1_ne
      (hNzCons (conj_ne_zero c.by1_ne) (hNzCons (conj_ne_zero c.bx0_ne) (hNzCons c.bx0_ne
        (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne
          (hNzCons (conj_ne_zero c.z11_ne) hNzNil)))))))
      (hNzCons c.by1_ne (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.z10_ne)
        (hNzCons c.z00_ne (hNzCons (conj_ne_zero c.z01_ne) hNzNil)))))
    have h7 := lc_peel_flip c.by1
      [conj c.bx0, c.bx0, c.z10, conj c.z00, c.z01, conj c.z11]
      [c.z11, conj c.z10, c.z00, conj c.z01]
      (by intro h; cases h) c.by1_ne
      (hNzCons (conj_ne_zero c.bx0_ne) (hNzCons c.bx0_ne (hNzCons c.z10_ne
        (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne (hNzCons (conj_ne_zero c.z11_ne) hNzNil))))))
      (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.z10_ne) (hNzCons c.z00_ne
        (hNzCons (conj_ne_zero c.z01_ne) hNzNil))))
    have h8 := lc_peel_flip c.bx0
      []
      [c.z10, conj c.z00, c.z01, conj c.z11, c.z11, conj c.z10, c.z00, conj c.z01]
      (by intro h; cases h) c.bx0_ne
      hNzNil
      (hNzCons c.z10_ne (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne
        (hNzCons (conj_ne_zero c.z11_ne) (hNzCons c.z11_ne (hNzCons (conj_ne_zero c.z10_ne)
          (hNzCons c.z00_ne (hNzCons (conj_ne_zero c.z01_ne) hNzNil))))))))
    have h9 := lc_peel c.z10
      [conj c.z00, c.z01, conj c.z11, c.z11]
      [c.z00, conj c.z01]
      (by intro h; cases h) c.z10_ne
      (hNzCons (conj_ne_zero c.z00_ne) (hNzCons c.z01_ne (hNzCons (conj_ne_zero c.z11_ne)
        (hNzCons c.z11_ne hNzNil))))
      (hNzCons c.z00_ne (hNzCons (conj_ne_zero c.z01_ne) hNzNil))
    have h10 := lc_peel_flip c.z00
      [c.z01, conj c.z11, c.z11]
      [conj c.z01]
      (by intro h; cases h) c.z00_ne
      (hNzCons c.z01_ne (hNzCons (conj_ne_zero c.z11_ne) (hNzCons c.z11_ne hNzNil)))
      (hNzCons (conj_ne_zero c.z01_ne) hNzNil)
    have h11 := lc_peel c.z01
      [conj c.z11, c.z11]
      []
      (by intro h; cases h) c.z01_ne
      (hNzCons (conj_ne_zero c.z11_ne) (hNzCons c.z11_ne hNzNil))
      hNzNil
    have h12 : lc [conj c.z11, c.z11] = rayCocycle c.z11 (conj c.z11) := by
      change rayCocycle (conj c.z11) c.z11 + 0 = _
      rw [rayCocycle_comm]; omega0
    have hChain :
        lc [c.tx0, c.ty1, conj c.tx1, conj c.ty0, c.by0, c.bx1, conj c.by1, conj c.bx0,
          c.bx0, c.z10, conj c.tx0, conj c.z00, c.z01, c.tx1, conj c.z11, conj c.bx1,
          c.by1, c.z11, conj c.ty1, conj c.z10, c.z00, c.ty0, conj c.z01, conj c.by0] =
        rayCocycle c.tx0 (conj c.tx0) + (rayCocycle c.ty1 (conj c.ty1) +
        (rayCocycle c.tx1 (conj c.tx1) + (rayCocycle c.ty0 (conj c.ty0) +
        (rayCocycle c.by0 (conj c.by0) + (rayCocycle c.bx1 (conj c.bx1) +
        (rayCocycle c.by1 (conj c.by1) + (rayCocycle c.bx0 (conj c.bx0) +
        (rayCocycle c.z10 (conj c.z10) + (rayCocycle c.z00 (conj c.z00) +
        (rayCocycle c.z01 (conj c.z01) + rayCocycle c.z11 (conj c.z11))))))))))) := by
      refine h1.trans (congrArg (rayCocycle c.tx0 (conj c.tx0) + ·) ?_)
      refine h2.trans (congrArg (rayCocycle c.ty1 (conj c.ty1) + ·) ?_)
      refine h3.trans (congrArg (rayCocycle c.tx1 (conj c.tx1) + ·) ?_)
      refine h4.trans (congrArg (rayCocycle c.ty0 (conj c.ty0) + ·) ?_)
      refine h5.trans (congrArg (rayCocycle c.by0 (conj c.by0) + ·) ?_)
      refine h6.trans (congrArg (rayCocycle c.bx1 (conj c.bx1) + ·) ?_)
      refine h7.trans (congrArg (rayCocycle c.by1 (conj c.by1) + ·) ?_)
      refine h8.trans (congrArg (rayCocycle c.bx0 (conj c.bx0) + ·) ?_)
      refine h9.trans (congrArg (rayCocycle c.z10 (conj c.z10) + ·) ?_)
      refine h10.trans (congrArg (rayCocycle c.z00 (conj c.z00) + ·) ?_)
      refine h11.trans (congrArg (rayCocycle c.z01 (conj c.z01) + ·) ?_)
      exact h12
    rw [hChain]
    omega0
  unfold CubeLinks.sphereBoxChern
  have hEq := hExpA.symm.trans hExpB
  omega0

/-- **Gapped voxel vanishing theorem:** if all 6 outward face holonomies of a 3-box `c` lie in
the rational half-sector `InHalfSector` (`Re h > 0 ∧ 2 |Im h| ≤ Re h`), then `c.sphereBoxChern = 0`. -/
theorem sphereBoxChern_zero_of_halfSector (c : CubeLinks)
    (hTop : InHalfSector c.holTop) (hBot : InHalfSector c.holBot)
    (hFront : InHalfSector c.holFront) (hBack : InHalfSector c.holBack)
    (hRight : InHalfSector c.holRight) (hLeft : InHalfSector c.holLeft) :
    c.sphereBoxChern = 0 := by
  rw [sphereBoxChern_eq_face_cocycles]
  have ⟨h12, h123⟩ := halfSector_triple_re_pos hTop hBot hFront
  have ⟨h45, h456⟩ := halfSector_triple_re_pos hBack hRight hLeft
  rw [rayCocycle_rightHalfPlane_zero hTop.1 hBot.1,
    rayCocycle_rightHalfPlane_zero h12 hFront.1,
    rayCocycle_rightHalfPlane_zero hBack.1 hRight.1,
    rayCocycle_rightHalfPlane_zero h45 hLeft.1,
    rayCocycle_rightHalfPlane_zero h123 h456]
  rfl

/-! ## Rational `3 × 3` Dirac Jacobian chirality and isolated Dirac box verification -/

/-- Exact `3 × 3` rational determinant of the Dirac Jacobian matrix
`J = [[j00, j01, j02], [j10, j11, j12], [j20, j21, j22]]`. -/
@[expose] def diracJacobianDet (j00 j01 j02 j10 j11 j12 j20 j21 j22 : Rational) : Rational :=
  j00 * (j11 * j22 - j12 * j21) -
  j01 * (j10 * j22 - j12 * j20) +
  j02 * (j10 * j21 - j11 * j20)

/-- Signed integer chirality `-sgn(det J) ∈ {-1, 0, +1}` of a nondegenerate 2D Dirac node
(giving the exact Chern jump `C(m₀ + δ) - C(m₀ - δ)` as `m` increases across `m₀`). -/
@[expose] def diracChirality (j00 j01 j02 j10 j11 j12 j20 j21 j22 : Rational) : Int :=
  let det := diracJacobianDet j00 j01 j02 j10 j11 j12 j20 j21 j22
  if (0 : Rational) < det then -1 else if det < 0 then 1 else 0

/-- Exact rational unnormalized occupied-band spinor `V(d)` for a 2-band Dirac vector
`d = (dx, dy, dz) ∈ ℚ³ \ {0}` at a box vertex `(x, y, z) ∈ {-1, +1}³` (using `r = 2 ≈ √3`
on the cube corners, south-pole chart when `0 ≤ dz` and north-pole chart when `dz < 0`). -/
@[expose] def diracSpinor (dx dy dz : Rational) : Canonical × Canonical :=
  if (0 : Rational) ≤ dz then (⟨-dx, dy⟩, ⟨2 + dz, 0⟩)
  else (⟨2 - dz, 0⟩, ⟨-dx, -dy⟩)

/-- Exact Gaussian-rational inner product `V_p^* V_q` of two 2-component spinors. -/
@[expose] def spinorOverlap (v w : Canonical × Canonical) : Canonical :=
  conj v.1 * w.1 + conj v.2 * w.2

/-- Exact `CubeLinks` on the canonical rational 3-box `{-1, +1}³` around an isolated
2D Dirac node with diagonal signs `(s1, s2, s3) ∈ {-1, +1}³`:
`d(x, y, z) = (s1 * x, s2 * y, s3 * z)`. -/
@[expose] def canonicalDiracBox (s1 s2 s3 : Bool) : CubeLinks :=
  let sgn : Bool → Rational := fun b => if b then 1 else -1
  let v : Bool → Bool → Bool → Canonical × Canonical := fun bx by_ bz =>
    diracSpinor (sgn s1 * sgn bx) (sgn s2 * sgn by_) (sgn s3 * sgn bz)
  let edge (a b : Canonical × Canonical) : Canonical := spinorOverlap a b
  { bottom :=
      { xFront := edge (v false false false) (v true false false)
        xBack := edge (v false true false) (v true true false)
        yLeft := edge (v false false false) (v false true false)
        yRight := edge (v true false false) (v true true false)
        xFront_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        xBack_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        yLeft_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        yRight_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel }
    top :=
      { xFront := edge (v false false true) (v true false true)
        xBack := edge (v false true true) (v true true true)
        yLeft := edge (v false false true) (v false true true)
        yRight := edge (v true false true) (v true true true)
        xFront_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        xBack_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        yLeft_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        yRight_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel }
    vertical :=
      { frontLeft := edge (v false false false) (v false false true)
        frontRight := edge (v true false false) (v true false true)
        backRight := edge (v true true false) (v true true true)
        backLeft := edge (v false true false) (v false true true)
        frontLeft_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        frontRight_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        backRight_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel
        backLeft_ne := by cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel } }

/-- **Dirac chirality theorem:** for every sign combination `(s1, s2, s3) ∈ {±1}³`,
the exact rational 2-sphere boundary Chern number `sphereBoxChern` of the isolated
Dirac 3-box equals `diracChirality(diag(s1, s2, s3)) = -(s1 * s2 * s3) ∈ {-1, +1}`! -/
theorem canonicalDiracBox_chern_eq_chirality (s1 s2 s3 : Bool) :
    (canonicalDiracBox s1 s2 s3).sphereBoxChern =
      diracChirality (if s1 then 1 else -1) 0 0 0 (if s2 then 1 else -1) 0 0 0 (if s3 then 1 else -1) := by
  cases s1 <;> cases s2 <;> cases s3 <;> decide +kernel

/-- Exact QWZ Dirac chirality at a high-symmetry point `(z₁, z₂) ∈ {(±1, ±1)}`:
`J = diag(z₁.re, z₂.re, 1)`, so chirality is `-sgn(z₁.re * z₂.re)`. -/
@[expose] def qwzNodeChirality (z₁ z₂ : Canonical) : Int :=
  diracChirality z₁.re 0 0 0 z₂.re 0 0 0 1

/-- QWZ phase transition at `m = 2`: single Dirac node at `(-1, -1)` gives jump `-1`. -/
theorem qwz_jump_m2 : qwzNodeChirality (-1) (-1) = -1 := by decide +kernel

/-- QWZ phase transition at `m = 0`: two Dirac nodes at `(1, -1)` and `(-1, 1)` give jump `+2`. -/
theorem qwz_jump_m0 : qwzNodeChirality 1 (-1) + qwzNodeChirality (-1) 1 = 2 := by decide +kernel

/-- QWZ phase transition at `m = -2`: single Dirac node at `(1, 1)` gives jump `-1`. -/
theorem qwz_jump_mNeg2 : qwzNodeChirality 1 1 = -1 := by decide +kernel

end

end Purelib.Topology.Chern.DiracJump
