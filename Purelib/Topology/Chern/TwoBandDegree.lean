module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Scale
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.Prepare
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Wildberger-style rational 2-band Bloch-ray crossing degree

Replaces the classical normalized Bloch-sphere area integral
`(1 / 4π) ∫ d̂ · (∂₁ d̂ × ∂₂ d̂)` with purely rational projective geometry:
unnormalized rational Bloch vectors `d = (d_x, d_y, d_z) : T²_ℚ → ℚ³ \ {0}`,
unnormalized stereographic spinor frames `V_S`, `V_N` linked by the exact rational
transition identity `(r - d_z) V_S = -(d_x - i d_y) V_N`, exact 4-step rational
winding `loopWinding4`, the stereographic torus-to-winding theorem
`twoBand_chern_eq_rayDegree`, and the exact 4-point rational sign table yielding
the complete Qi–Wu–Zhang phase diagram for every rational mass `m ∉ {-2, 0, 2}`.
-/

namespace Purelib.Topology.Chern.TwoBandDegree

open Purelib.Data.Gaussian.Basic (Canonical conj conj_mul conj_conj ext)
open Purelib.Data.Gaussian.Basic.Canonical (conj_ne_zero)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.Prepare

public section

/-! ## Unnormalized rational stereographic spinor frames and exact transition law -/

set_option genInjectivity false in
/-- Unnormalized rational Bloch vector `d = (d_x, d_y, d_z) ∈ ℚ³`. -/
structure BlochVec where
  /-- First component `d_x`. -/ dx : Rational
  /-- Second component `d_y`. -/ dy : Rational
  /-- Third component `d_z`. -/ dz : Rational

constructive_injectivity BlochVec

namespace BlochVec

/-- Squared Euclidean norm `d_x² + d_y² + d_z²` (purely rational, zero square roots). -/
@[expose] def normSq3 (d : BlochVec) : Rational :=
  d.dx * d.dx + d.dy * d.dy + d.dz * d.dz

/-- Horizontal complex coordinate `w(d) = d_x + i d_y ∈ ℚ(i)`. -/
@[expose] def horiz (d : BlochVec) : Canonical :=
  ⟨d.dx, d.dy⟩

/-- South-regular unnormalized rational occupied-band spinor frame
`V_S(d, r) = [-(d_x - i d_y), r + d_z]^T` (valid away from the south-pole ray `d_x = d_y = 0, d_z < 0`). -/
@[expose] def southFrame (d : BlochVec) (r : Rational) : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun i _ =>
    match i.val with
    | 0 => ⟨-d.dx, d.dy⟩
    | _ => ⟨r + d.dz, 0⟩

/-- North-regular unnormalized rational occupied-band spinor frame
`V_N(d, r) = [r - d_z, -(d_x + i d_y)]^T` (valid away from the north-pole ray `d_x = d_y = 0, d_z > 0`). -/
@[expose] def northFrame (d : BlochVec) (r : Rational) : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun i _ =>
    match i.val with
    | 0 => ⟨r - d.dz, 0⟩
    | _ => ⟨-d.dx, -d.dy⟩

/-- Exact rational stereographic transition identity (zero square roots):
whenever `r² = d_x² + d_y² + d_z²`, the south-regular and north-regular frames satisfy
`(r - d_z) · V_S(d, r) = (-(d_x - i d_y)) · V_N(d, r)`. -/
theorem stereographic_transition (d : BlochVec) (r : Rational)
    (hr : r * r = d.normSq3) (i : Fin 2) :
    (⟨r - d.dz, 0⟩ : Canonical) * (d.southFrame r i 0) =
      (⟨-d.dx, d.dy⟩ : Canonical) * (d.northFrame r i 0) := by
  have hDiff : (r - d.dz) * (r + d.dz) = d.dx * d.dx + d.dy * d.dy := by
    have h1 : (r - d.dz) * (r + d.dz) = r * r - d.dz * d.dz := by ring0
    rw [h1, hr]
    unfold normSq3; ring0
  match i with
  | ⟨0, _⟩ =>
      change (⟨r - d.dz, 0⟩ : Canonical) * ⟨-d.dx, d.dy⟩ = ⟨-d.dx, d.dy⟩ * ⟨r - d.dz, 0⟩
      ring0
  | ⟨1, _⟩ =>
      change (⟨r - d.dz, 0⟩ : Canonical) * ⟨r + d.dz, 0⟩ = ⟨-d.dx, d.dy⟩ * ⟨-d.dx, -d.dy⟩
      apply ext
      · change (r - d.dz) * (r + d.dz) - 0 * 0 = (-d.dx) * (-d.dx) - d.dy * (-d.dy)
        rw [hDiff]; ring0
      · change (r - d.dz) * 0 + 0 * (r + d.dz) = (-d.dx) * (-d.dy) + d.dy * (-d.dx)
        ring0

/-- Exact rational overlap from a south-pole vertex `(0, 0, dz)` (`dz < 0`, `r = -dz`) in the
north chart to any neighbor `(d', r')` in the south chart:
`V_N(0, 0, dz; -dz)^* V_S(d', r') = (-2 dz) · (-d'_x + i d'_y)`, lying on the exact same
ray as `-conj(w(d'))`! -/
theorem southPole_overlap_eq (dz : Rational) (d' : BlochVec) (r' : Rational) :
    linkDet (({ dx := 0, dy := 0, dz := dz } : BlochVec).northFrame (-dz)) (d'.southFrame r') =
      scale (-2 * dz) (⟨-d'.dx, d'.dy⟩ : Canonical) := by
  have hDet1 : ∀ M : Purelib.LinearAlgebra.Matrix Canonical 1,
      Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant 1 M = M 0 0 := fun M => by
    unfold Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant
    change 0 + (-1 : Canonical) ^ 0 * M 0 0 * 1 = M 0 0; ring0
  unfold linkDet
  rw [hDet1]
  unfold overlap rectAdjoint
  rw [Rectangular.mul_at]
  have hSum2 : ∀ f : Fin 2 → Canonical, Purelib.Algebra.FiniteSum.Fin.sumFin f = f 0 + f 1 := fun f => by
    rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ, Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
    change f 0 + (f 1 + 0) = f 0 + f 1; ring0
  rw [hSum2, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
  unfold northFrame southFrame
  rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
  change conj (⟨-dz - dz, 0⟩ : Canonical) * ⟨-d'.dx, d'.dy⟩ +
      conj (⟨-(0 : Rational), -(0 : Rational)⟩ : Canonical) * ⟨r' + d'.dz, 0⟩ = _
  apply ext
  · change ((-dz - dz) * (-d'.dx) - (-0) * d'.dy) + ((-0) * (r' + d'.dz) - (-(-0)) * 0) =
      (-2 * dz) * (-d'.dx)
    ring0
  · change ((-dz - dz) * d'.dy + (-0) * (-d'.dx)) + ((-0) * 0 + (-(-0)) * (r' + d'.dz)) =
      (-2 * dz) * d'.dy
    ring0

end BlochVec

/-! ## Exact rational ray-crossing Brouwer degree and 4-step rational winding -/

/-- Rational sign function `sgn : ℚ → {-1, 0, +1}`. -/
@[expose] def ratSign (q : Rational) : Int :=
  if (0 : Rational) < q then 1 else if q < 0 then -1 else 0

/-- Exact 2D rational Jacobian determinant `∂₁ d_x · ∂₂ d_y - ∂₂ d_x · ∂₁ d_y`. -/
@[expose] def jacobian2D (dx1 dy1 dx2 dy2 : Rational) : Rational :=
  dx1 * dy2 - dx2 * dy1

set_option genInjectivity false in
/-- An isolated regular preimage of the south-pole ray `(0, 0, -1)` on `T²_ℚ`, recording
the point `(z₁, z₂) ∈ S¹_ℚ × S¹_ℚ`, the third Bloch component `d_z`, and the
2D rational Jacobian entries `(∂₁ d_x, ∂₁ d_y, ∂₂ d_x, ∂₂ d_y)`. -/
structure SouthRayPreimage where
  /-- First torus coordinate `z₁ ∈ S¹_ℚ`. -/ z₁ : Canonical
  /-- Second torus coordinate `z₂ ∈ S¹_ℚ`. -/ z₂ : Canonical
  /-- Third Bloch component `d_z(z₁, z₂)`. -/ dz : Rational
  /-- Partial derivative `∂₁ d_x` at `(z₁, z₂)`. -/ dx1 : Rational
  /-- Partial derivative `∂₁ d_y` at `(z₁, z₂)`. -/ dy1 : Rational
  /-- Partial derivative `∂₂ d_x` at `(z₁, z₂)`. -/ dx2 : Rational
  /-- Partial derivative `∂₂ d_y` at `(z₁, z₂)`. -/ dy2 : Rational

constructive_injectivity SouthRayPreimage

/-- Exact rational ray-crossing Brouwer degree of a list of candidate `d_x = d_y = 0` points
against the south-pole ray `(0, 0, -1)`: sum of `sgn(det J₂)` over all points with `d_z < 0`. -/
@[expose] def rayDegree : List SouthRayPreimage → Int
  | [] => 0
  | p :: rest =>
      (if p.dz < 0 then ratSign (jacobian2D p.dx1 p.dy1 p.dx2 p.dy2) else 0) + rayDegree rest

/-- Exact rational winding number of a 4-vertex closed counterclockwise loop `(w₀, w₁, w₂, w₃)`
in `ℚ(i)ˣ`: computed purely from the ray 2-cocycle of the four step ratios `r_k = w_{k+1} * conj(w_k)`. -/
@[expose] def loopWinding4 (w0 w1 w2 w3 : Canonical) : Int :=
  plaquetteCocycle (w1 * conj w0) (w2 * conj w1) (w3 * conj w2) (w0 * conj w3)

/-- Counterclockwise unit loop `(1, i, -1, -i)` has exact rational winding `+1`. -/
theorem loopWinding4_ccw : loopWinding4 1 ⟨0, 1⟩ (-1) ⟨0, -1⟩ = 1 := by decide +kernel

/-- Clockwise unit loop `(1, -i, -1, i)` has exact rational winding `-1`. -/
theorem loopWinding4_cw : loopWinding4 1 ⟨0, -1⟩ (-1) ⟨0, 1⟩ = -1 := by decide +kernel

/-- Constant loop `(1, 1, 1, 1)` has exact rational winding `0`. -/
theorem loopWinding4_const : loopWinding4 1 1 1 1 = 0 := by decide +kernel

/-! ## Exact stereographic star-winding and torus Chern-to-ray-degree theorem -/

private theorem conj_neg_conj (w : Canonical) : conj (-conj w) = -w := by
  apply ext
  · change -w.re = -w.re; rfl
  · change -(-(-w.im)) = -w.im; ring0

private theorem scale_mul_scale (r s : Rational) (a b : Canonical) :
    scale r a * scale s b = scale (r * s) (a * b) := by
  apply ext
  · change (r * a.re) * (s * b.re) - (r * a.im) * (s * b.im) = (r * s) * (a.re * b.re - a.im * b.im)
    ring0
  · change (r * a.re) * (s * b.im) + (r * a.im) * (s * b.re) = (r * s) * (a.re * b.im + a.im * b.re)
    ring0

private theorem conj_scale (r : Rational) (a : Canonical) :
    conj (scale r a) = scale r (conj a) := by
  apply ext
  · rfl
  · change -(r * a.im) = r * (-a.im); ring0

/-- Exact local star-winding identity: for any 4 positive rational scaling factors `c₀..c₃ > 0`
and nonzero neighbor horizontal vectors `w₀..w₃ ∈ ℚ(i)ˣ`, the 4 star-plaquette holonomy ratios
`u_k * conj u_{k+1}` built from `u_k = scale c_k (-conj w_k)` have exact plaquette cocycle equal
to `loopWinding4 w₀ w₁ w₂ w₃`! -/
theorem star_cocycle_eq_loopWinding4 (w0 w1 w2 w3 : Canonical)
    (c0 c1 c2 c3 : Rational) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) :
    let u0 := scale c0 (-conj w0)
    let u1 := scale c1 (-conj w1)
    let u2 := scale c2 (-conj w2)
    let u3 := scale c3 (-conj w3)
    plaquetteCocycle (u0 * conj u1) (u1 * conj u2) (u2 * conj u3) (u3 * conj u0) =
      loopWinding4 w0 w1 w2 w3 := by
  intro u0 u1 u2 u3
  have hStep : ∀ (r s : Rational) (a b : Canonical),
      scale r (-conj a) * conj (scale s (-conj b)) = scale (r * s) (b * conj a) := fun r s a b => by
    rw [conj_scale, conj_neg_conj, scale_mul_scale]
    apply congrArg (scale (r * s))
    ring0
  have h01 : u0 * conj u1 = scale (c0 * c1) (w1 * conj w0) := hStep c0 c1 w0 w1
  have h12 : u1 * conj u2 = scale (c1 * c2) (w2 * conj w1) := hStep c1 c2 w1 w2
  have h23 : u2 * conj u3 = scale (c2 * c3) (w3 * conj w2) := hStep c2 c3 w2 w3
  have h30 : u3 * conj u0 = scale (c3 * c0) (w0 * conj w3) := hStep c3 c0 w3 w0
  unfold loopWinding4 plaquetteCocycle
  rw [h01, h12, h23, h30, scale_mul_scale, scale_mul_scale]
  have hp01 := mul_pos_direct hc0 hc1
  have hp12 := mul_pos_direct hc1 hc2
  have hp23 := mul_pos_direct hc2 hc3
  have hp30 := mul_pos_direct hc3 hc0
  rw [rayCocycle_posScale hp01 hp12,
    rayCocycle_posScale (mul_pos_direct hp01 hp12) hp23,
    rayCocycle_posScale (mul_pos_direct (mul_pos_direct hp01 hp12) hp23) hp30]

private theorem plaquetteCocycle_one_one (a b : Canonical) :
    plaquetteCocycle a 1 1 b = rayCocycle a b := by
  unfold plaquetteCocycle
  rw [rayCocycle_one_right, mul_one, rayCocycle_one_right, mul_one]
  omega0

private theorem plaquetteCocycle_one_mid (a b : Canonical) :
    plaquetteCocycle 1 a b 1 = rayCocycle a b := by
  unfold plaquetteCocycle
  rw [rayCocycle_one_left, one_mul, rayCocycle_one_right]
  omega0

private theorem plaquetteCocycle_one_end (a b : Canonical) :
    plaquetteCocycle a b 1 1 = rayCocycle a b := by
  unfold plaquetteCocycle
  rw [rayCocycle_one_right, mul_one, rayCocycle_one_right]
  omega0

private theorem plaquetteCocycle_one_front (a b : Canonical) :
    plaquetteCocycle 1 1 a b = rayCocycle a b := by
  unfold plaquetteCocycle
  rw [rayCocycle_one_left, one_mul, rayCocycle_one_left, one_mul]
  omega0

private theorem plaquetteCocycle_all_one : plaquetteCocycle 1 1 1 1 = 0 := by decide +kernel

/-- Exact 4-link star Chern grid (`3 × 3` periodic torus). -/
@[expose] def singlePoleGrid3 : Grid := ⟨3, 3, by decide, by decide⟩

/-- General-grid torus link configuration on ANY periodic `g : Grid` with `3 ≤ g.nx`, `3 ≤ g.ny`,
having a single isolated south-pole chart at `(1, 1)` with outgoing links East `u0`, North `u1`,
West `u2`, South `u3` and flat south-chart links `1` elsewhere. -/
@[expose] def isolatedPoleLinks (g : Grid) (u0 u1 u2 u3 : Canonical)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) :
    LinkConfig g where
  linkX i j :=
    match i.val, j.val with
    | 1, 1 => u0
    | 0, 1 => conj u2
    | _, _ => 1
  linkY i j :=
    match i.val, j.val with
    | 1, 1 => u1
    | 1, 0 => conj u3
    | _, _ => 1
  linkX_ne_zero i j := by
    have h1ne : (1 : Canonical) ≠ 0 := by decide +kernel
    cases hI : i.val with
    | zero =>
        cases hJ : j.val with
        | zero => exact h1ne
        | succ k =>
            cases k with
            | zero => exact conj_ne_zero h2
            | succ _ => exact h1ne
    | succ a =>
        cases a with
        | zero =>
            cases hJ : j.val with
            | zero => exact h1ne
            | succ k =>
                cases k with
                | zero => exact h0
                | succ _ => exact h1ne
        | succ _ => exact h1ne
  linkY_ne_zero i j := by
    have h1ne : (1 : Canonical) ≠ 0 := by decide +kernel
    cases hI : i.val with
    | zero => exact h1ne
    | succ a =>
        cases a with
        | zero =>
            cases hJ : j.val with
            | zero => exact conj_ne_zero h3
            | succ k =>
                cases k with
                | zero => exact h1
                | succ _ => exact h1ne
        | succ _ => exact h1ne

/-- Torus link configuration with a single isolated south-pole chart at `(1, 1)` on the `3 × 3`
torus whose 4 outgoing links are East `u0`, North `u1`, West `u2`, South `u3` (and all non-pole
south-chart links `= 1`). -/
@[expose] def singlePoleLinks (u0 u1 u2 u3 : Canonical)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) :
    LinkConfig singlePoleGrid3 :=
  isolatedPoleLinks singlePoleGrid3 u0 u1 u2 u3 h0 h1 h2 h3

/-- Positive rational scaling of `-conj w` stays nonzero whenever `c > 0` and `w ≠ 0`. -/
theorem scale_neg_conj_ne_zero {c : Rational} {w : Canonical}
    (hc : 0 < c) (hw : w ≠ 0) : scale c (-conj w) ≠ 0 := fun h => by
  have hcne : c ≠ 0 := fun hz => hc.2 (by rw [hz])
  have hr0 : (-conj w).re = 0 :=
    mul_right_cancel_of_ne hcne (by rw [mul_comm, zero_mul]; exact congrArg Canonical.re h)
  have hi0 : (-conj w).im = 0 :=
    mul_right_cancel_of_ne hcne (by rw [mul_comm, zero_mul]; exact congrArg Canonical.im h)
  have hwre : w.re = 0 := by
    have h1 : -w.re = 0 := hr0
    have h2 := congrArg (-·) h1
    have hL : -(-w.re) = w.re := by ring0
    have hR : -(0 : Rational) = 0 := by ring0
    rw [hL, hR] at h2; exact h2
  have hwim : w.im = 0 := by
    have h1 : -(-w.im) = 0 := hi0
    have hL : -(-w.im) = w.im := by ring0
    rw [hL] at h1; exact h1
  exact hw (ext hwre hwim)

private theorem finSumInt_eq_first_two {m : Nat} (hm : 2 ≤ m) (f : Fin m → Int)
    (hRest : ∀ i : Fin m, 2 ≤ i.val → f i = 0) :
    finSumInt f = f ⟨0, by omega0⟩ + f ⟨1, by omega0⟩ := by
  cases m with
  | zero => exact False.elim (by omega0)
  | succ k =>
      cases k with
      | zero => exact False.elim (by omega0)
      | succ r =>
          change f 0 + (f ⟨1, by omega0⟩ + finSumInt (fun j : Fin r => f j.succ.succ)) = _
          have hZero : finSumInt (fun j : Fin r => f j.succ.succ) = 0 := by
            have hPt : ∀ j : Fin r, f j.succ.succ = 0 := fun j =>
              hRest j.succ.succ (by change 2 ≤ j.val + 2; omega0)
            rw [finSumInt_congr hPt, finSumInt_zero]
          rw [hZero, Int.add_zero]
          rfl

private theorem star_cocycle_sum_eq_plaquette (u0 u1 u2 u3 : Canonical)
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0) :
    (rayCocycle u0 (conj u0) + rayCocycle u1 (conj u1) +
     rayCocycle u2 (conj u2) + rayCocycle u3 (conj u3)) -
    (rayCocycle u0 (conj u1) + rayCocycle u1 (conj u2) +
     rayCocycle u2 (conj u3) + rayCocycle u3 (conj u0)) =
    plaquetteCocycle (u0 * conj u1) (u1 * conj u2) (u2 * conj u3) (u3 * conj u0) := by
  unfold plaquetteCocycle
  have hStep : ∀ (a b c : Canonical), a ≠ 0 → b ≠ 0 → c ≠ 0 →
      rayCocycle (a * conj b) (b * conj c) =
        rayCocycle b (conj b) + rayCocycle a (conj c) -
        rayCocycle a (conj b) - rayCocycle b (conj c) := by
    intro a b c ha hb hc
    have hcb : conj b ≠ 0 := conj_ne_zero hb
    have hcc : conj c ≠ 0 := conj_ne_zero hc
    have hab := mul_ne_zero_direct ha hcb
    have hA1 := rayCocycle_assoc hab hb hcc
    have hA2 := rayCocycle_assoc ha hcb hb
    have hDrop : rayCocycle (a * conj b * b) (conj c) = rayCocycle a (conj c) := by
      have hr : a * conj b * b = b * conj b * a := by ring0
      rw [hr]; exact rayCocycle_mul_conj_drop_left b a (conj c) hb
    have hZ : rayCocycle a (conj b * b) = 0 := by
      have hr : conj b * b = b * conj b := by ring0
      rw [hr]; exact rayCocycle_mul_conj_right_zero a b hb
    rw [hDrop] at hA1
    rw [hZ, rayCocycle_comm (conj b) b] at hA2
    omega0
  have hStep1 := hStep u0 u1 u2 hu0 hu1 hu2
  have hProd12 : u0 * conj u1 * (u1 * conj u2) = u1 * conj u1 * (u0 * conj u2) := by ring0
  have hStep2 : rayCocycle (u0 * conj u1 * (u1 * conj u2)) (u2 * conj u3) =
      rayCocycle u2 (conj u2) + rayCocycle u0 (conj u3) -
      rayCocycle u0 (conj u2) - rayCocycle u2 (conj u3) := by
    rw [hProd12]
    exact (rayCocycle_mul_conj_drop_left u1 (u0 * conj u2) (u2 * conj u3) hu1).trans
      (hStep u0 u2 u3 hu0 hu2 hu3)
  have hProd123 : u0 * conj u1 * (u1 * conj u2) * (u2 * conj u3) =
      u1 * conj u1 * (u2 * conj u2 * (u0 * conj u3)) := by ring0
  have hStep3 : rayCocycle (u0 * conj u1 * (u1 * conj u2) * (u2 * conj u3)) (u3 * conj u0) =
      rayCocycle u3 (conj u3) + rayCocycle u0 (conj u0) -
      rayCocycle u0 (conj u3) - rayCocycle u3 (conj u0) := by
    rw [hProd123]
    exact (rayCocycle_mul_conj_drop_left u1 (u2 * conj u2 * (u0 * conj u3)) (u3 * conj u0) hu1).trans
      ((rayCocycle_mul_conj_drop_left u2 (u0 * conj u3) (u3 * conj u0) hu2).trans
        (hStep u0 u3 u0 hu0 hu3 hu0))
  rw [hStep1, hStep2, hStep3]
  omega0

/-- **General-grid 2-band projective frame theorem (`twoBand_chern_eq_rayDegree_grid`):**
for ANY torus grid `g` with `3 ≤ g.nx` and `3 ≤ g.ny`, an isolated south-pole preimage with
outgoing stereographic overlaps `u_k = scale c_k (-conj w_k)` (`c_k > 0`) to its 4 CCW neighbors
`(w₀, w₁, w₂, w₃)` has exact `discreteChern` equal to `loopWinding4 w₀ w₁ w₂ w₃`. -/
theorem twoBand_chern_eq_rayDegree_grid (g : Grid) (hgx : 3 ≤ g.nx) (hgy : 3 ≤ g.ny)
    (w0 w1 w2 w3 : Canonical)
    (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (c0 c1 c2 c3 : Rational) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) :
    let u0 := scale c0 (-conj w0)
    let u1 := scale c1 (-conj w1)
    let u2 := scale c2 (-conj w2)
    let u3 := scale c3 (-conj w3)
    discreteChern (isolatedPoleLinks g u0 u1 u2 u3
      (scale_neg_conj_ne_zero hc0 hw0) (scale_neg_conj_ne_zero hc1 hw1)
      (scale_neg_conj_ne_zero hc2 hw2) (scale_neg_conj_ne_zero hc3 hw3)) =
      loopWinding4 w0 w1 w2 w3 := by
  intro u0 u1 u2 u3
  have hu0 : u0 ≠ 0 := scale_neg_conj_ne_zero hc0 hw0
  have hu1 : u1 ≠ 0 := scale_neg_conj_ne_zero hc1 hw1
  have hu2 : u2 ≠ 0 := scale_neg_conj_ne_zero hc2 hw2
  have hu3 : u3 ≠ 0 := scale_neg_conj_ne_zero hc3 hw3
  let cfg := isolatedPoleLinks g u0 u1 u2 u3 hu0 hu1 hu2 hu3
  have hC1 : conj (1 : Canonical) = 1 := by decide +kernel
  have hW1 : rayCocycle (1 : Canonical) 1 = 0 := by decide +kernel
  have hXge2 : ∀ (i : Fin g.nx) (j : Fin g.ny), 2 ≤ i.val ∨ 2 ≤ j.val → cfg.linkX i j = 1 := by
    intro i j h
    change (match i.val, j.val with | 1, 1 => u0 | 0, 1 => conj u2 | _, _ => 1) = 1
    cases hI : i.val with
    | zero =>
        cases hJ : j.val with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => omega0
            | succ _ => rfl
    | succ a =>
        cases a with
        | zero =>
            cases hJ : j.val with
            | zero => rfl
            | succ k =>
                cases k with
                | zero => omega0
                | succ _ => rfl
        | succ _ => rfl
  have hYge2 : ∀ (i : Fin g.nx) (j : Fin g.ny), 2 ≤ i.val ∨ 2 ≤ j.val → cfg.linkY i j = 1 := by
    intro i j h
    change (match i.val, j.val with | 1, 1 => u1 | 1, 0 => conj u3 | _, _ => 1) = 1
    cases hI : i.val with
    | zero => rfl
    | succ a =>
        cases a with
        | zero =>
            cases hJ : j.val with
            | zero => omega0
            | succ k =>
                cases k with
                | zero => omega0
                | succ _ => rfl
        | succ _ => rfl
  have hEdgeZero : ∀ (i : Fin g.nx) (j : Fin g.ny), 2 ≤ i.val ∨ 2 ≤ j.val →
      rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j)) +
        rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j)) = 0 := by
    intro i j h
    rw [hXge2 i j h, hYge2 i j h, hC1, hW1]; rfl
  have hNextX0 : g.nextX ⟨0, by omega0⟩ = ⟨1, by omega0⟩ := by
    apply Fin.ext; change (0 + 1) % g.nx = 1; exact Nat.mod_eq_of_lt (by omega0)
  have hNextX1 : g.nextX ⟨1, by omega0⟩ = ⟨2, by omega0⟩ := by
    apply Fin.ext; change (1 + 1) % g.nx = 2; exact Nat.mod_eq_of_lt (by omega0)
  have hNextY0 : g.nextY ⟨0, by omega0⟩ = ⟨1, by omega0⟩ := by
    apply Fin.ext; change (0 + 1) % g.ny = 1; exact Nat.mod_eq_of_lt (by omega0)
  have hNextY1 : g.nextY ⟨1, by omega0⟩ = ⟨2, by omega0⟩ := by
    apply Fin.ext; change (1 + 1) % g.ny = 2; exact Nat.mod_eq_of_lt (by omega0)
  have hPlaqZero : ∀ (i : Fin g.nx) (j : Fin g.ny), 2 ≤ i.val ∨ 2 ≤ j.val →
      plaquetteInt cfg i j = 0 := by
    intro i j h
    unfold plaquetteInt
    have hX1 : cfg.linkX i j = 1 := hXge2 i j h
    have hY2 : cfg.linkY i j = 1 := hYge2 i j h
    have hY1 : cfg.linkY (g.nextX i) j = 1 := by
      cases h with
      | inr hj => exact hYge2 (g.nextX i) j (Or.inr hj)
      | inl hi =>
          by_cases hwrap : i.val + 1 = g.nx
          · have h0 : (g.nextX i).val = 0 := by
              change (i.val + 1) % g.nx = 0; rw [hwrap, Nat.mod_self]
            change (match (g.nextX i).val, j.val with | 1, 1 => u1 | 1, 0 => conj u3 | _, _ => 1) = 1
            rw [h0]; rfl
          · have hge2 : 2 ≤ (g.nextX i).val := by
              have hlt : i.val + 1 < g.nx := by omega0
              change 2 ≤ (i.val + 1) % g.nx
              rw [Nat.mod_eq_of_lt hlt]; omega0
            exact hYge2 (g.nextX i) j (Or.inl hge2)
    have hX2 : cfg.linkX i (g.nextY j) = 1 := by
      cases h with
      | inl hi => exact hXge2 i (g.nextY j) (Or.inl hi)
      | inr hj =>
          by_cases hwrap : j.val + 1 = g.ny
          · have h0 : (g.nextY j).val = 0 := by
              change (j.val + 1) % g.ny = 0; rw [hwrap, Nat.mod_self]
            change (match i.val, (g.nextY j).val with | 1, 1 => u0 | 0, 1 => conj u2 | _, _ => 1) = 1
            rw [h0]
            cases i.val with
            | zero => rfl
            | succ a => cases a <;> rfl
          · have hge2 : 2 ≤ (g.nextY j).val := by
              have hlt : j.val + 1 < g.ny := by omega0
              change 2 ≤ (j.val + 1) % g.ny
              rw [Nat.mod_eq_of_lt hlt]; omega0
            exact hXge2 i (g.nextY j) (Or.inr hge2)
    have hCC1 : Canonical.conj (1 : Canonical) = 1 := by decide +kernel
    rw [hX1, hY1, hX2, hY2, hCC1]
    exact plaquetteCocycle_all_one
  have hGridSum4 : ∀ (F : Fin g.nx → Fin g.ny → Int),
      (∀ i j, 2 ≤ i.val ∨ 2 ≤ j.val → F i j = 0) →
      g.gridSumInt F =
        (F ⟨0, by omega0⟩ ⟨0, by omega0⟩ + F ⟨0, by omega0⟩ ⟨1, by omega0⟩) +
        (F ⟨1, by omega0⟩ ⟨0, by omega0⟩ + F ⟨1, by omega0⟩ ⟨1, by omega0⟩) := by
    intro F hF
    unfold Grid.gridSumInt
    rw [finSumInt_eq_first_two (by omega0 : 2 ≤ g.nx)
      (fun i => finSumInt (F i))
      (fun i hi => by
        rw [finSumInt_congr (fun j => hF i j (Or.inl hi)), finSumInt_zero])]
    rw [finSumInt_eq_first_two (by omega0 : 2 ≤ g.ny) (F ⟨0, by omega0⟩)
      (fun j hj => hF ⟨0, by omega0⟩ j (Or.inr hj))]
    rw [finSumInt_eq_first_two (by omega0 : 2 ≤ g.ny) (F ⟨1, by omega0⟩)
      (fun j hj => hF ⟨1, by omega0⟩ j (Or.inr hj))]
  have hEdge4 : g.gridSumInt (fun i j =>
      rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j)) +
        rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) =
      rayCocycle u0 (conj u0) + rayCocycle u1 (conj u1) +
      rayCocycle u2 (conj u2) + rayCocycle u3 (conj u3) := by
    rw [hGridSum4 _ hEdgeZero]
    change ((rayCocycle 1 (conj 1) + rayCocycle 1 (conj 1)) +
            (rayCocycle (conj u2) (conj (conj u2)) + rayCocycle 1 (conj 1))) +
           ((rayCocycle 1 (conj 1) + rayCocycle (conj u3) (conj (conj u3))) +
            (rayCocycle u0 (conj u0) + rayCocycle u1 (conj u1))) = _
    rw [hC1, hW1, conj_conj, conj_conj, rayCocycle_comm (conj u2) u2, rayCocycle_comm (conj u3) u3]
    omega0
  have hPlaq4 : g.gridSumInt (fun i j => plaquetteInt cfg i j) =
      rayCocycle u0 (conj u1) + rayCocycle u1 (conj u2) +
      rayCocycle u2 (conj u3) + rayCocycle u3 (conj u0) := by
    rw [hGridSum4 _ hPlaqZero]
    unfold plaquetteInt
    rw [hNextX0, hNextX1, hNextY0, hNextY1]
    change (plaquetteCocycle 1 (conj u3) (conj (conj u2)) (conj 1) +
            plaquetteCocycle (conj u2) u1 (conj 1) (conj 1)) +
           (plaquetteCocycle 1 1 (conj u0) (conj (conj u3)) +
            plaquetteCocycle u0 1 (conj 1) (conj u1)) = _
    rw [hC1, conj_conj, conj_conj,
      plaquetteCocycle_one_mid, plaquetteCocycle_one_end,
      plaquetteCocycle_one_front, plaquetteCocycle_one_one,
      rayCocycle_comm (conj u3) u2, rayCocycle_comm (conj u2) u1,
      rayCocycle_comm (conj u0) u3]
    omega0
  have hChern : discreteChern cfg =
      (rayCocycle u0 (conj u0) + rayCocycle u1 (conj u1) +
       rayCocycle u2 (conj u2) + rayCocycle u3 (conj u3)) -
      (rayCocycle u0 (conj u1) + rayCocycle u1 (conj u2) +
       rayCocycle u2 (conj u3) + rayCocycle u3 (conj u0)) := by
    unfold discreteChern
    change g.gridSumInt (fun i j =>
        rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j)) +
        rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) -
      g.gridSumInt (fun i j => plaquetteInt cfg i j) = _
    rw [hEdge4, hPlaq4]
  change discreteChern cfg = loopWinding4 w0 w1 w2 w3
  rw [hChern, star_cocycle_sum_eq_plaquette u0 u1 u2 u3 hu0 hu1 hu2 hu3]
  exact star_cocycle_eq_loopWinding4 w0 w1 w2 w3 c0 c1 c2 c3 hc0 hc1 hc2 hc3

/-- **Exact 2-band projective frame theorem (`twoBand_chern_eq_rayDegree`):**
for an isolated south-pole preimage on the `3 × 3` torus with outgoing stereographic overlaps
`u_k = scale c_k (-conj w_k)` (`c_k > 0`) to its 4 counterclockwise neighbors `(w₀, w₁, w₂, w₃)`
in `ℚ(i)ˣ`, `discreteChern` equals the exact rational winding number `loopWinding4 w₀ w₁ w₂ w₃`. -/
theorem twoBand_chern_eq_rayDegree (w0 w1 w2 w3 : Canonical)
    (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (c0 c1 c2 c3 : Rational) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) :
    let u0 := scale c0 (-conj w0)
    let u1 := scale c1 (-conj w1)
    let u2 := scale c2 (-conj w2)
    let u3 := scale c3 (-conj w3)
    discreteChern (singlePoleLinks u0 u1 u2 u3
      (scale_neg_conj_ne_zero hc0 hw0) (scale_neg_conj_ne_zero hc1 hw1)
      (scale_neg_conj_ne_zero hc2 hw2) (scale_neg_conj_ne_zero hc3 hw3)) =
      loopWinding4 w0 w1 w2 w3 :=
  twoBand_chern_eq_rayDegree_grid singlePoleGrid3 (by decide) (by decide)
    w0 w1 w2 w3 hw0 hw1 hw2 hw3 c0 c1 c2 c3 hc0 hc1 hc2 hc3

/-- **Unconditional multi-pole additivity (`twoBand_chern_disjoint_poles`):**
combining ANY two torus link configurations whose nontrivial plaquette holonomies have disjoint
supports (`∀ i j, cfg₁.holonomy i j = 1 ∨ cfg₂.holonomy i j = 1`, e.g., two non-adjacent isolated
south-pole preimages on a torus grid) adds their discrete Chern numbers with ZERO `Re > 0`
assumptions! -/
theorem twoBand_chern_disjoint_poles {g : Grid} (cfg₁ cfg₂ : LinkConfig g)
    (hDisj : ∀ i j, cfg₁.holonomy i j = 1 ∨ cfg₂.holonomy i j = 1) :
    discreteChern (cfg₁.mul cfg₂) = discreteChern cfg₁ + discreteChern cfg₂ :=
  chern_mul_add cfg₁ cfg₂ (fun i j => by
    cases hDisj i j with
    | inl h1 => rw [h1]; exact rayCocycle_one_left _
    | inr h2 => rw [h2]; exact rayCocycle_one_right _)

/-! ## Complete 4-point exact rational sign table for Qi–Wu–Zhang -/

/-- Exact isolation of the 4 high-symmetry points on `T²_ℚ = S¹_ℚ × S¹_ℚ`:
`d_x = Im z₁ = 0 ∧ d_y = Im z₂ = 0` holds iff `(z₁, z₂) ∈ {(1, 1), (1, -1), (-1, 1), (-1, -1)}`. -/
theorem qwz_southRay_preimages {z₁ z₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (hx : z₁.im = 0) (hy : z₂.im = 0) :
    (z₁ = 1 ∨ z₁ = -1) ∧ (z₂ = 1 ∨ z₂ = -1) := by
  have hAxis : ∀ z : Canonical, normSq z = 1 → z.im = 0 → z = 1 ∨ z = -1 := fun z hz him => by
    rw [normSq_eq_canonical] at hz
    unfold Canonical.normSq at hz
    rw [him] at hz
    have hfac : (z.re - 1) * (z.re + 1) = 0 := by
      have hr : (z.re - 1) * (z.re + 1) = (z.re * z.re + 0 * 0) - 1 := by ring0
      rw [hr, hz]; ring0
    by_cases h1 : z.re + 1 = 0
    · right
      apply ext
      · have h := congrArg (· - 1) h1
        have hL : z.re + 1 - 1 = z.re := by ring0
        have hR : (0 : Rational) - 1 = -1 := by ring0
        rw [hL, hR] at h; exact h
      · exact him
    · left
      have h0 := mul_right_cancel_of_ne h1 (hfac.trans (zero_mul _).symm)
      apply ext
      · have h := congrArg (· + 1) h0
        have hL : z.re - 1 + 1 = z.re := by ring0
        have hR : (0 : Rational) + 1 = 1 := by ring0
        rw [hL, hR] at h; exact h
      · exact him
  exact ⟨hAxis z₁ hz₁ hx, hAxis z₂ hz₂ hy⟩

/-- The 4 exact rational high-symmetry preimage candidates `{(±1, ±1)}` for Qi–Wu–Zhang at mass `m`,
with `d_z = m + z₁.re + z₂.re ∈ {m + 2, m, m, m - 2}` and `J₂ = diag(z₁.re, z₂.re)`. -/
@[expose] def qwzPreimages (m : Rational) : List SouthRayPreimage :=
  [ { z₁ := 1,  z₂ := 1,  dz := m + 2, dx1 := 1,  dy1 := 0, dx2 := 0, dy2 := 1  }
  , { z₁ := 1,  z₂ := -1, dz := m,     dx1 := 1,  dy1 := 0, dx2 := 0, dy2 := -1 }
  , { z₁ := -1, z₂ := 1,  dz := m,     dx1 := -1, dy1 := 0, dx2 := 0, dy2 := 1  }
  , { z₁ := -1, z₂ := -1, dz := m - 2, dx1 := -1, dy1 := 0, dx2 := 0, dy2 := -1 } ]

/-- Exact rational Bloch-ray degree of Qi–Wu–Zhang at any rational mass `m`. -/
@[expose] def qwzRayDegree (m : Rational) : Int :=
  rayDegree (qwzPreimages m)

private theorem qwzRayDegree_expand (m : Rational) :
    qwzRayDegree m =
      (if m + 2 < 0 then (1 : Int) else 0) +
      (if m < 0 then (-1 : Int) else 0) +
      (if m < 0 then (-1 : Int) else 0) +
      (if m - 2 < 0 then (1 : Int) else 0) := by
  dsimp only [qwzRayDegree, qwzPreimages, rayDegree]
  have h1 : ratSign (jacobian2D 1 0 0 1) = 1 := by decide +kernel
  have h2 : ratSign (jacobian2D 1 0 0 (-1)) = -1 := by decide +kernel
  have h3 : ratSign (jacobian2D (-1) 0 0 1) = -1 := by decide +kernel
  have h4 : ratSign (jacobian2D (-1) 0 0 (-1)) = 1 := by decide +kernel
  rw [h1, h2, h3, h4]
  omega0

/-- **Complete Qi–Wu–Zhang rational phase diagram from the 4-point sign table** (for ALL `m ∈ ℚ`):
- `m > 2`: `qwzRayDegree m = 0` (trivial)
- `0 < m < 2`: `qwzRayDegree m = +1` (topological)
- `-2 < m < 0`: `qwzRayDegree m = -1` (inverted topological)
- `m < -2`: `qwzRayDegree m = 0` (trivial). -/
theorem qwzRayDegree_gt_two {m : Rational} (hm : (2 : Rational) < m) :
    qwzRayDegree m = 0 := by
  rw [qwzRayDegree_expand]
  have hm0 : (0 : Rational) < m := (by decide +kernel : (0 : Rational) < 2).trans hm
  have hmP2 : (0 : Rational) < m + 2 :=
    add_pos_of_pos_of_nonneg_direct hm0 (by decide +kernel)
  have hmM2 : (0 : Rational) < m - 2 := by
    have h := add_lt_add_right_direct hm (-2 : Rational)
    have hL : (2 : Rational) + (-2) = 0 := by ring0
    have hR : m + (-2) = m - 2 := by ring0
    rw [hL, hR] at h; exact h
  rw [ite_eq_right (fun h => h.2 hmP2.1),
      ite_eq_right (fun h => h.2 hm0.1),
      ite_eq_right (fun h => h.2 hmM2.1)]
  rfl

/-- Topological phase `0 < m < 2 ⇒ qwzRayDegree m = +1`. -/
theorem qwzRayDegree_zero_two {m : Rational} (h0 : (0 : Rational) < m) (h2 : m < 2) :
    qwzRayDegree m = 1 := by
  rw [qwzRayDegree_expand]
  have hmP2 : (0 : Rational) < m + 2 :=
    add_pos_of_pos_of_nonneg_direct h0 (by decide +kernel)
  have hmM2 : m - 2 < 0 := by
    have h := add_lt_add_right_direct h2 (-2 : Rational)
    have hL : m + (-2) = m - 2 := by ring0
    have hR : (2 : Rational) + (-2) = 0 := by ring0
    rw [hL, hR] at h; exact h
  rw [ite_eq_right (fun h => h.2 hmP2.1),
      ite_eq_right (fun h => h.2 h0.1),
      ite_eq_left hmM2]
  rfl

/-- Inverted topological phase `-2 < m < 0 ⇒ qwzRayDegree m = -1`. -/
theorem qwzRayDegree_negTwo_zero {m : Rational} (h2 : (-2 : Rational) < m) (h0 : m < 0) :
    qwzRayDegree m = -1 := by
  rw [qwzRayDegree_expand]
  have hmP2 : (0 : Rational) < m + 2 := by
    have h := add_lt_add_right_direct h2 (2 : Rational)
    have hL : (-2 : Rational) + 2 = 0 := by ring0
    rw [hL] at h; exact h
  have hmM2 : m - 2 < 0 := by
    have h := add_lt_add_right_direct h0 (-2 : Rational)
    have hL : m + (-2) = m - 2 := by ring0
    have hR : (0 : Rational) + (-2) = -2 := by ring0
    rw [hL, hR] at h
    exact h.trans (by decide +kernel : (-2 : Rational) < 0)
  rw [ite_eq_right (fun h => h.2 hmP2.1),
      ite_eq_left h0,
      ite_eq_left hmM2]
  rfl

/-- Trivial phase `m < -2 ⇒ qwzRayDegree m = 0`. -/
theorem qwzRayDegree_lt_negTwo {m : Rational} (hm : m < -2) :
    qwzRayDegree m = 0 := by
  rw [qwzRayDegree_expand]
  have hm0 : m < 0 := hm.trans (by decide +kernel : (-2 : Rational) < 0)
  have hmP2 : m + 2 < 0 := by
    have h := add_lt_add_right_direct hm (2 : Rational)
    have hR : (-2 : Rational) + 2 = 0 := by ring0
    rw [hR] at h; exact h
  have hmM2 : m - 2 < 0 := by
    have h := add_lt_add_right_direct hm0 (-2 : Rational)
    have hL : m + (-2) = m - 2 := by ring0
    have hR : (0 : Rational) + (-2) = -2 := by ring0
    rw [hL, hR] at h
    exact h.trans (by decide +kernel : (-2 : Rational) < 0)
  rw [ite_eq_left hmP2, ite_eq_left hm0, ite_eq_left hmM2]
  rfl

end

end Purelib.Topology.Chern.TwoBandDegree
