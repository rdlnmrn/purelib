module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
import Purelib.Geometry.Poncelet.Porism
public import Purelib.Geometry.Poncelet.ClosureCriterion
import Purelib.Tactic.Ring

/-!
# Confocal conics, Wildberger rational billiard reflection, and the Poncelet–Birkhoff porism

Formalizes confocal conic families `C : b x² + a y² - a b z² = 0` and
`D_λ : (b - λ) x² + (a - λ) y² - (a - λ)(b - λ) z² = 0` using rational squared semi-axes
`(a, b, λ)` (zero square roots). Proves the **Wildberger Rational Equal-Spread Reflection Law**
(`lineNormalSpread` equality between incoming and outgoing tangents at every affine impact point),
the exact confocal pencil smoothness characterization (`a ≠ b ∧ λ ≠ 0`), exact `n = 3, 4`
periodic billiard laws, and the **Poncelet–Birkhoff Periodic Billiard Porism**.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic (cubicDisc)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Confocal conic pairs and characteristic pencil cubic -/

/-- Outer confocal ellipse/conic `b x² + a y² - a b z² = 0` with squared semi-axes `a, b ≠ 0`. -/
@[expose] def confocalOuter (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : SmoothConic K :=
  ⟨⟨⟨b, a, -(a * b)⟩, ⟨0, 0, 0⟩⟩, by
    have hDet : (⟨⟨b, a, -(a * b)⟩, ⟨0, 0, 0⟩⟩ : Sym3 K).det = -(a ^ 2 * b ^ 2) := by
      unfold Sym3.det; ring1
    rw [hDet]
    exact ExplicitField.neg_ne_zero_of_ne_zero
      (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero ha)
        (ExplicitField.square_nonzero_of_nonzero hb))⟩

/-- Inner confocal conic `(b - λ) x² + (a - λ) y² - (a - λ)(b - λ) z² = 0` (`λ ≠ a, b`). -/
@[expose] def confocalInner (a b lam : K) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) : SmoothConic K :=
  ⟨⟨⟨b - lam, a - lam, -((a - lam) * (b - lam))⟩, ⟨0, 0, 0⟩⟩, by
    have hDet : (⟨⟨b - lam, a - lam, -((a - lam) * (b - lam))⟩, ⟨0, 0, 0⟩⟩ : Sym3 K).det =
        -((a - lam) ^ 2 * (b - lam) ^ 2) := by
      unfold Sym3.det; ring1
    rw [hDet]
    exact ExplicitField.neg_ne_zero_of_ne_zero
      (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hal)
        (ExplicitField.square_nonzero_of_nonzero hbl))⟩

/-- Exact factored pencil determinant of a confocal pair `(C, D_λ)`:
`det(t A + B_λ) = (b t + b - λ)(a t + a - λ)(-a b t - (a - λ)(b - λ))`. -/
theorem confocal_pencil_det_eq (a b lam t : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) :
    (Sym3.pencil t (confocalOuter a b ha hb).mat (confocalInner a b lam hal hbl).mat).det =
      (b * t + (b - lam)) * (a * t + (a - lam)) * (-(a * b) * t - (a - lam) * (b - lam)) := by
  unfold confocalOuter confocalInner Sym3.pencil Sym3.det
  dsimp only; ring1

/-- Normalized pencil coefficient `a₁ = r₁ + r₂ + r₁ r₂` where `r₁ = b/(b - λ)`, `r₂ = a/(a - λ)`. -/
theorem confocal_pencilA1 (a b lam : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) :
    pencilA1 (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) =
      b / (b - lam) + a / (a - lam) + b / (b - lam) * (a / (a - lam)) := by
  unfold pencilA1
  set p := a - lam
  set q := b - lam
  have hNum : pencilDelta1 (confocalOuter a b ha hb).mat (confocalInner a b lam hal hbl).mat =
      -(b * p ^ 2 * q + a * p * q ^ 2 + a * b * p * q) := by
    unfold pencilDelta1 confocalOuter confocalInner symTrace Sym3.adj
    dsimp only [p, q]; ring1
  have hDen : (confocalInner a b lam hal hbl).mat.det = -(p ^ 2 * q ^ 2) := by
    unfold confocalInner Sym3.det; dsimp only [p, q]; ring1
  rw [hNum, hDen]
  have hpq2 : p ^ 2 * q ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hal)
      (ExplicitField.square_nonzero_of_nonzero hbl)
  have hNeg : -(p ^ 2 * q ^ 2) ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hpq2
  apply ExplicitField.eq_of_mul_eq_mul_right hpq2
  calc -(b * p ^ 2 * q + a * p * q ^ 2 + a * b * p * q) / -(p ^ 2 * q ^ 2) * (p ^ 2 * q ^ 2)
      = -(-(b * p ^ 2 * q + a * p * q ^ 2 + a * b * p * q) / -(p ^ 2 * q ^ 2) * -(p ^ 2 * q ^ 2)) := by
          ring1
    _ = -(-(b * p ^ 2 * q + a * p * q ^ 2 + a * b * p * q)) := by
          rw [ExplicitField.div_mul_cancel _ hNeg]
    _ = b * p ^ 2 * q + a * p * q ^ 2 + a * b * p * q := by ring1
    _ = (b / q * q) * p ^ 2 * q + (a / p * p) * p * q ^ 2 + (a / p * p) * (b / q * q) * p * q := by
          rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
    _ = (b / q + a / p + b / q * (a / p)) * (p ^ 2 * q ^ 2) := by ring1

/-- Normalized pencil coefficient `a₂ = r₁ r₂ (1 + r₁ + r₂)`. -/
theorem confocal_pencilA2 (a b lam : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) :
    pencilA2 (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) =
      b / (b - lam) * (a / (a - lam)) * (1 + b / (b - lam) + a / (a - lam)) := by
  unfold pencilA2
  set p := a - lam
  set q := b - lam
  have hNum : pencilDelta2 (confocalOuter a b ha hb).mat (confocalInner a b lam hal hbl).mat =
      -(a ^ 2 * b * q + a * b ^ 2 * p + a * b * p * q) := by
    unfold pencilDelta2 confocalOuter confocalInner symTrace Sym3.adj
    dsimp only [p, q]; ring1
  have hDen : (confocalInner a b lam hal hbl).mat.det = -(p ^ 2 * q ^ 2) := by
    unfold confocalInner Sym3.det; dsimp only [p, q]; ring1
  rw [hNum, hDen]
  have hpq2 : p ^ 2 * q ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hal)
      (ExplicitField.square_nonzero_of_nonzero hbl)
  have hNeg : -(p ^ 2 * q ^ 2) ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hpq2
  apply ExplicitField.eq_of_mul_eq_mul_right hpq2
  calc -(a ^ 2 * b * q + a * b ^ 2 * p + a * b * p * q) / -(p ^ 2 * q ^ 2) * (p ^ 2 * q ^ 2)
      = -(-(a ^ 2 * b * q + a * b ^ 2 * p + a * b * p * q) / -(p ^ 2 * q ^ 2) * -(p ^ 2 * q ^ 2)) := by
          ring1
    _ = -(-(a ^ 2 * b * q + a * b ^ 2 * p + a * b * p * q)) := by
          rw [ExplicitField.div_mul_cancel _ hNeg]
    _ = a ^ 2 * b * q + a * b ^ 2 * p + a * b * p * q := by ring1
    _ = (a / p * p) ^ 2 * (b / q * q) * q + (a / p * p) * (b / q * q) ^ 2 * p +
          (a / p * p) * (b / q * q) * p * q := by
          rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
    _ = b / q * (a / p) * (1 + b / q + a / p) * (p ^ 2 * q ^ 2) := by ring1

/-- Normalized pencil coefficient `a₃ = r₁² r₂²`. -/
theorem confocal_pencilA3 (a b lam : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) :
    pencilA3 (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) =
      (b / (b - lam)) ^ 2 * (a / (a - lam)) ^ 2 := by
  unfold pencilA3 pencilDelta3 confocalOuter confocalInner Sym3.det
  dsimp only
  set p := a - lam
  set q := b - lam
  have hpq2 : p ^ 2 * q ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hal)
      (ExplicitField.square_nonzero_of_nonzero hbl)
  have hNeg : -(p ^ 2 * q ^ 2) ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hpq2
  have hL : (b * (a * -(a * b) - 0 * 0) - 0 * (0 * -(a * b) - 0 * 0) + 0 * (0 * 0 - a * 0)) /
        (q * (p * -(p * q) - 0 * 0) - 0 * (0 * -(p * q) - 0 * 0) + 0 * (0 * 0 - p * 0)) =
      (-(a ^ 2 * b ^ 2)) / (-(p ^ 2 * q ^ 2)) := by
    congr 1 <;> ring1
  rw [hL]
  apply ExplicitField.eq_of_mul_eq_mul_right hpq2
  calc -(a ^ 2 * b ^ 2) / -(p ^ 2 * q ^ 2) * (p ^ 2 * q ^ 2)
      = -(-(a ^ 2 * b ^ 2) / -(p ^ 2 * q ^ 2) * -(p ^ 2 * q ^ 2)) := by ring1
    _ = -(-(a ^ 2 * b ^ 2)) := by rw [ExplicitField.div_mul_cancel _ hNeg]
    _ = (b / q * q) ^ 2 * (a / p * p) ^ 2 := by
          rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]; ring1
    _ = (b / q) ^ 2 * (a / p) ^ 2 * (p ^ 2 * q ^ 2) := by ring1

/-- Exact smoothness characterization for confocal conics `(C, D_λ)`:
`PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) ↔ a ≠ b ∧ lam ≠ 0`. -/
theorem confocal_pencilSmooth_iff (a b lam : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hal : a - lam ≠ 0) (hbl : b - lam ≠ 0) :
    PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) ↔
      a ≠ b ∧ lam ≠ 0 := by
  unfold PencilSmooth
  rw [confocal_pencilA1, confocal_pencilA2, confocal_pencilA3]
  set r1 := b / (b - lam)
  set r2 := a / (a - lam)
  have hDisc : cubicDisc (r1 * r2 * (1 + r1 + r2)) ((r1 + r2 + r1 * r2) * (r1 ^ 2 * r2 ^ 2))
      ((r1 ^ 2 * r2 ^ 2) ^ 2) =
      r1 ^ 6 * r2 ^ 6 * (r1 - r2) ^ 2 * (r1 - 1) ^ 2 * (r2 - 1) ^ 2 := by
    unfold cubicDisc; ring1
  rw [hDisc]
  have hr1 : r1 ≠ 0 := ExplicitField.div_ne_zero hb hbl
  have hr2 : r2 ≠ 0 := ExplicitField.div_ne_zero ha hal
  have hr1m1 : (r1 - 1) * (b - lam) = lam := by
    dsimp only [r1]
    calc (b / (b - lam) - 1) * (b - lam) = b / (b - lam) * (b - lam) - (b - lam) := by ring1
      _ = b - (b - lam) := by rw [ExplicitField.div_mul_cancel _ hbl]
      _ = lam := by ring1
  have hr2m1 : (r2 - 1) * (a - lam) = lam := by
    dsimp only [r2]
    calc (a / (a - lam) - 1) * (a - lam) = a / (a - lam) * (a - lam) - (a - lam) := by ring1
      _ = a - (a - lam) := by rw [ExplicitField.div_mul_cancel _ hal]
      _ = lam := by ring1
  have hrDiff : (r1 - r2) * ((b - lam) * (a - lam)) = (a - b) * lam := by
    dsimp only [r1, r2]
    calc (b / (b - lam) - a / (a - lam)) * ((b - lam) * (a - lam))
        = (b / (b - lam) * (b - lam)) * (a - lam) - (a / (a - lam) * (a - lam)) * (b - lam) := by
            ring1
      _ = b * (a - lam) - a * (b - lam) := by
            rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
      _ = (a - b) * lam := by ring1
  constructor
  · intro hNe
    refine ⟨fun hab => hNe ?_, fun hlam => hNe ?_⟩
    · have h0 : r1 - r2 = 0 :=
        ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.mul_ne_zero hbl hal)
          (by rw [hrDiff, hab]; ring1)
      rw [h0]; ring1
    · have h0 : r1 - 1 = 0 :=
        ExplicitField.eq_zero_of_mul_eq_zero_right hbl (by rw [hr1m1, hlam])
      rw [h0]; ring1
  · rintro ⟨hab, hlam⟩
    have hr1m1Ne : r1 - 1 ≠ 0 := fun h0 => hlam (by rw [← hr1m1, h0, zero_mul])
    have hr2m1Ne : r2 - 1 ≠ 0 := fun h0 => hlam (by rw [← hr2m1, h0, zero_mul])
    have hrDiffNe : r1 - r2 ≠ 0 := fun h0 =>
      ExplicitField.mul_ne_zero (ExplicitField.sub_ne_zero_of_ne hab) hlam
        (by rw [← hrDiff, h0, zero_mul])
    exact ExplicitField.mul_ne_zero
      (ExplicitField.mul_ne_zero
        (ExplicitField.mul_ne_zero
          (ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hr1 6)
            (ExplicitField.pow_ne_zero_of_ne_zero hr2 6))
          (ExplicitField.square_nonzero_of_nonzero hrDiffNe))
        (ExplicitField.square_nonzero_of_nonzero hr1m1Ne))
      (ExplicitField.square_nonzero_of_nonzero hr2m1Ne)

/-! ## Wildberger Rational Equal-Spread Reflection Law -/

/-- Rational spread (squared sine of the angle) between a line with equation `u X + v Y + w Z = 0`
(direction `(-v, u)`) and a normal vector `(nx, ny)`:
`s = (u * nx + v * ny)² / ((u² + v²) * (nx² + ny²))`. -/
@[expose] def lineNormalSpread (u v nx ny : K) : K :=
  (u * nx + v * ny) ^ 2 / ((u ^ 2 + v ^ 2) * (nx ^ 2 + ny ^ 2))

/-- Outward normal direction `(b x, a y)` to the confocal ellipse `b x² + a y² = a b` at `(x, y)`. -/
@[expose] def confocalNormal (a b x y : K) : K × K :=
  (b * x, a * y)

/-- Core denominator-free algebraic lemma for Wildberger equal-spread reflection on confocal conics:
if `(u₁, v₁)` and `(u₂, v₂)` both satisfy the confocal tangent quadratic
`(a - λ - x²) u² - 2 x y u v + (b - λ - y²) v² = 0` at a point `(x, y)` on `b x² + a y² = a b`,
then `(u₁ (b x) + v₁ (a y))² (u₂² + v₂²) = (u₂ (b x) + v₂ (a y))² (u₁² + v₁²)`. -/
private theorem confocal_tangent_quad_equal_spread [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (a b lam x y u1 v1 u2 v2 : K)
    (hOnC : b * x ^ 2 + a * y ^ 2 = a * b)
    (hQ1 : (a - lam - x ^ 2) * u1 ^ 2 - 2 * x * y * u1 * v1 + (b - lam - y ^ 2) * v1 ^ 2 = 0)
    (hQ2 : (a - lam - x ^ 2) * u2 ^ 2 - 2 * x * y * u2 * v2 + (b - lam - y ^ 2) * v2 ^ 2 = 0) :
    (u1 * (b * x) + v1 * (a * y)) ^ 2 * (u2 ^ 2 + v2 ^ 2) =
      (u2 * (b * x) + v2 * (a * y)) ^ 2 * (u1 ^ 2 + v1 ^ 2) := by
  set nx := b * x
  set ny := a * y
  set c2 := a - lam - x ^ 2
  set c1 := -(2 * x * y)
  set c0 := b - lam - y ^ 2
  have hDiffFac : (u1 * nx + v1 * ny) ^ 2 * (u2 ^ 2 + v2 ^ 2) -
      (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2) =
      -(u1 * v2 - u2 * v1) *
        ((u1 * u2 - v1 * v2) * (2 * nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2)) := by
    ring1
  have hConfocalZero : (c0 - c2) * (2 * nx * ny) - c1 * (ny ^ 2 - nx ^ 2) = 0 := by
    calc (c0 - c2) * (2 * nx * ny) - c1 * (ny ^ 2 - nx ^ 2)
        = 2 * x * y * (a - b) * (b * x ^ 2 + a * y ^ 2 - a * b) := by
            dsimp only [c0, c2, c1, nx, ny]; ring1
      _ = 2 * x * y * (a - b) * (a * b - a * b) := by rw [hOnC]
      _ = 0 := by ring1
  have hGoalZero : (u1 * nx + v1 * ny) ^ 2 * (u2 ^ 2 + v2 ^ 2) -
      (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2) = 0 := by
    rw [hDiffFac]
    by_cases hDet : u1 * v2 - u2 * v1 = 0
    · rw [hDet]; ring1
    · -- Derive the three homogeneous Vieta relations from hQ1, hQ2 and u1*v2 - u2*v1 ≠ 0!
      have hV1 : c2 * (u1 * v2 + u2 * v1) + c1 * (v1 * v2) = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hDet
        calc (u1 * v2 - u2 * v1) * (c2 * (u1 * v2 + u2 * v1) + c1 * (v1 * v2))
            = v2 ^ 2 * (c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2) -
              v1 ^ 2 * (c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2) := by ring1
          _ = v2 ^ 2 * 0 - v1 ^ 2 * 0 := by
                have h1 : c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ1]; ring1
                have h2 : c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ2]; ring1
                rw [h1, h2]
          _ = 0 := by ring1
      have hV2 : c2 * (u1 * u2) - c0 * (v1 * v2) = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hDet
        calc (u1 * v2 - u2 * v1) * (c2 * (u1 * u2) - c0 * (v1 * v2))
            = u2 * v2 * (c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2) -
              u1 * v1 * (c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2) := by ring1
          _ = u2 * v2 * 0 - u1 * v1 * 0 := by
                have h1 : c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ1]; ring1
                have h2 : c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ2]; ring1
                rw [h1, h2]
          _ = 0 := by ring1
      have hV3 : c1 * (u1 * u2) + c0 * (u1 * v2 + u2 * v1) = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hDet
        calc (u1 * v2 - u2 * v1) * (c1 * (u1 * u2) + c0 * (u1 * v2 + u2 * v1))
            = u1 ^ 2 * (c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2) -
              u2 ^ 2 * (c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2) := by ring1
          _ = u1 ^ 2 * 0 - u2 ^ 2 * 0 := by
                have h1 : c2 * u1 ^ 2 + c1 * u1 * v1 + c0 * v1 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ1]; ring1
                have h2 : c2 * u2 ^ 2 + c1 * u2 * v2 + c0 * v2 ^ 2 = 0 := by
                  dsimp only [c2, c1, c0]; rw [← hQ2]; ring1
                rw [h1, h2]
          _ = 0 := by ring1
      suffices hMid : (u1 * u2 - v1 * v2) * (2 * nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2) = 0 by
        rw [hMid, mul_zero]
      by_cases hc2 : c2 ≠ 0
      · apply ExplicitField.eq_zero_of_mul_eq_zero_left hc2
        calc c2 * ((u1 * u2 - v1 * v2) * (2 * nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2))
            = (c2 * (u1 * u2) - c0 * (v1 * v2)) * (2 * nx * ny) +
              (c2 * (u1 * v2 + u2 * v1) + c1 * (v1 * v2)) * (ny ^ 2 - nx ^ 2) +
              v1 * v2 * ((c0 - c2) * (2 * nx * ny) - c1 * (ny ^ 2 - nx ^ 2)) := by ring1
          _ = 0 * (2 * nx * ny) + 0 * (ny ^ 2 - nx ^ 2) + v1 * v2 * 0 := by
                rw [hV2, hV1, hConfocalZero]
          _ = 0 := by ring1
      · have hc2Zero : c2 = 0 := by
          by_cases h : c2 = 0
          · exact h
          · exact False.elim (hc2 h)
        by_cases hc0 : c0 ≠ 0
        · apply ExplicitField.eq_zero_of_mul_eq_zero_left hc0
          calc c0 * ((u1 * u2 - v1 * v2) * (2 * nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2))
              = (c2 * (u1 * u2) - c0 * (v1 * v2)) * (2 * nx * ny) +
                (c1 * (u1 * u2) + c0 * (u1 * v2 + u2 * v1)) * (ny ^ 2 - nx ^ 2) +
                u1 * u2 * ((c0 - c2) * (2 * nx * ny) - c1 * (ny ^ 2 - nx ^ 2)) := by
                  ring1
            _ = 0 * (2 * nx * ny) + 0 * (ny ^ 2 - nx ^ 2) + u1 * u2 * 0 := by
                  rw [hV2, hV3, hConfocalZero]
            _ = 0 := by ring1
        · have hc0Zero : c0 = 0 := by
            by_cases h : c0 = 0
            · exact h
            · exact False.elim (hc0 h)
          rw [hc0Zero, hc2Zero] at hConfocalZero
          by_cases hc1 : c1 = 0
          · -- Since c1 = -2 x y = 0 and 2 ≠ 0, x * y = 0.
            have hxy0 : x * y = 0 := by
              apply ExplicitField.eq_zero_of_mul_eq_zero_left hTwo
              calc 2 * (x * y) = -(-(2 * x * y)) := by ring1
                _ = -0 := by rw [← hc1]
                _ = 0 := by ring1
            -- Also c2 = 0 and c0 = 0 means x^2 = a - lam, y^2 = b - lam; and nx * ny = a b x y = 0!
            have hnxny : nx * ny = 0 := by
              dsimp only [nx, ny]; calc b * x * (a * y) = a * b * (x * y) := by ring1
                _ = a * b * 0 := by rw [hxy0]
                _ = 0 := by ring1
            -- Since c2 = c1 = c0 = 0 and x*y = 0, both nx^2 = 0 and ny^2 = 0 follow from hOnC.
            have hnx2 : nx ^ 2 = 0 := by
              by_cases hx0 : x = 0
              · dsimp only [nx]; rw [hx0]; ring1
              · have hy0 : y = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hx0 hxy0
                have hbl0 : b = lam := by
                  have h0 : b - lam - 0 ^ 2 = 0 := by
                    calc b - lam - 0 ^ 2 = b - lam - y ^ 2 := by rw [hy0]
                      _ = 0 := hc0Zero
                  calc b = (b - lam - 0 ^ 2) + lam := by ring1
                    _ = 0 + lam := by rw [h0]
                    _ = lam := by ring1
                have hx2 : x ^ 2 = a - b := by
                  rw [hbl0]
                  calc x ^ 2 = (a - lam) - c2 := by dsimp only [c2]; ring1
                    _ = (a - lam) - 0 := by rw [hc2Zero]
                    _ = a - lam := by ring1
                have hb2 : b ^ 2 = 0 := by
                  calc b ^ 2 = a * b - b * (a - b) := by ring1
                    _ = a * b - b * x ^ 2 := by rw [hx2]
                    _ = (b * x ^ 2 + a * y ^ 2) - b * x ^ 2 := by rw [hOnC]
                    _ = (b * x ^ 2 + a * 0 ^ 2) - b * x ^ 2 := by rw [hy0]
                    _ = 0 := by ring1
                dsimp only [nx]; calc (b * x) ^ 2 = b ^ 2 * x ^ 2 := by ring1
                  _ = 0 * x ^ 2 := by rw [hb2]
                  _ = 0 := by ring1
            have hny2 : ny ^ 2 = 0 := by
              by_cases hy0 : y = 0
              · dsimp only [ny]; rw [hy0]; ring1
              · have hx0 : x = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hy0 hxy0
                have hal0 : a = lam := by
                  have h0 : a - lam - 0 ^ 2 = 0 := by
                    calc a - lam - 0 ^ 2 = a - lam - x ^ 2 := by rw [hx0]
                      _ = 0 := hc2Zero
                  calc a = (a - lam - 0 ^ 2) + lam := by ring1
                    _ = 0 + lam := by rw [h0]
                    _ = lam := by ring1
                have hy2 : y ^ 2 = b - a := by
                  rw [hal0]
                  calc y ^ 2 = (b - lam) - c0 := by dsimp only [c0]; ring1
                    _ = (b - lam) - 0 := by rw [hc0Zero]
                    _ = b - lam := by ring1
                have ha2 : a ^ 2 = 0 := by
                  calc a ^ 2 = a * b - a * (b - a) := by ring1
                    _ = a * b - a * y ^ 2 := by rw [hy2]
                    _ = (b * x ^ 2 + a * y ^ 2) - a * y ^ 2 := by rw [hOnC]
                    _ = (b * 0 ^ 2 + a * y ^ 2) - a * y ^ 2 := by rw [hx0]
                    _ = 0 := by ring1
                dsimp only [ny]; calc (a * y) ^ 2 = a ^ 2 * y ^ 2 := by ring1
                  _ = 0 * y ^ 2 := by rw [ha2]
                  _ = 0 := by ring1
            calc (u1 * u2 - v1 * v2) * (2 * nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2)
                = 2 * (u1 * u2 - v1 * v2) * (nx * ny) + (u1 * v2 + u2 * v1) * (ny ^ 2 - nx ^ 2) := by ring1
              _ = 2 * (u1 * u2 - v1 * v2) * 0 + (u1 * v2 + u2 * v1) * (0 - 0) := by
                    rw [hnxny, hnx2, hny2]
              _ = 0 := by ring1
          · -- c1 ≠ 0, c0 = c2 = 0 ⇒ u1*u2 = 0, v1*v2 = 0, and ny² - nx² = 0!
            rw [hc2Zero] at hV1
            rw [hc0Zero] at hV3
            have hv12 : v1 * v2 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hc1 (by rw [← hV1]; ring1)
            have hu12 : u1 * u2 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hc1 (by rw [← hV3]; ring1)
            have hnyx : ny ^ 2 - nx ^ 2 = 0 := by
              apply ExplicitField.eq_zero_of_mul_eq_zero_left hc1
              calc c1 * (ny ^ 2 - nx ^ 2) = -((0 - 0) * (2 * nx * ny) - c1 * (ny ^ 2 - nx ^ 2)) := by ring1
                _ = -0 := by rw [hConfocalZero]
                _ = 0 := by ring1
            rw [hu12, hv12, hnyx]; ring1
  calc (u1 * nx + v1 * ny) ^ 2 * (u2 ^ 2 + v2 ^ 2)
      = ((u1 * nx + v1 * ny) ^ 2 * (u2 ^ 2 + v2 ^ 2) -
          (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2)) +
        (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2) := by ring1
    _ = 0 + (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2) := by rw [hGoalZero]
    _ = (u2 * nx + v2 * ny) ^ 2 * (u1 ^ 2 + v1 ^ 2) := by ring1

/-- **Wildberger Rational Equal-Spread Reflection Law (denominator-free form)**:
at any affine impact point `P = [x : y : 1]` of a Poncelet flag `f` on confocal conics
`(confocalOuter a b, confocalInner a b lam)`, the incoming chord `f.line` and the reflected
outgoing chord `(f.sigma2 hTwo).line` satisfy the exact equal-spread cross-product identity
with the normal `(b x, a y)` to `C` at `P`. -/
theorem confocal_reflection_spread_eq_cross [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a b lam : K} {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (f : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (hAff : f.point.coords.s ≠ 0) :
    let x := f.point.coords.t / f.point.coords.s
    let y := f.point.coords.r / f.point.coords.s
    let n := confocalNormal a b x y
    let ℓ1 := f.line.coords
    let ℓ2 := (f.sigma2 hTwo).line.coords
    (ℓ1.t * n.1 + ℓ1.r * n.2) ^ 2 * (ℓ2.t ^ 2 + ℓ2.r ^ 2) =
      (ℓ2.t * n.1 + ℓ2.r * n.2) ^ 2 * (ℓ1.t ^ 2 + ℓ1.r ^ 2) := by
  intro x y n ℓ1 ℓ2
  have hS2 : f.point.coords.s ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hAff
  have hxMul : x * f.point.coords.s = f.point.coords.t := ExplicitField.div_mul_cancel _ hAff
  have hyMul : y * f.point.coords.s = f.point.coords.r := ExplicitField.div_mul_cancel _ hAff
  have hOnC : b * x ^ 2 + a * y ^ 2 = a * b := by
    have hC := f.onOuter
    unfold SmoothConic.contains confocalOuter Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot at hC
    dsimp only at hC
    have h0 : (b * x ^ 2 + a * y ^ 2 - a * b) * f.point.coords.s ^ 2 = 0 := by
      calc (b * x ^ 2 + a * y ^ 2 - a * b) * f.point.coords.s ^ 2
          = b * (x * f.point.coords.s) ^ 2 + a * (y * f.point.coords.s) ^ 2 -
            a * b * f.point.coords.s ^ 2 := by ring1
        _ = b * f.point.coords.t ^ 2 + a * f.point.coords.r ^ 2 - a * b * f.point.coords.s ^ 2 := by
              rw [hxMul, hyMul]
        _ = _ := by rw [← hC]; ring1
    have hSub := ExplicitField.eq_zero_of_mul_eq_zero_right hS2 h0
    calc b * x ^ 2 + a * y ^ 2 = (b * x ^ 2 + a * y ^ 2 - a * b) + a * b := by ring1
      _ = 0 + a * b := by rw [hSub]
      _ = a * b := by ring1
  have hQuad : ∀ g : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl),
      g.point = f.point →
      (a - lam - x ^ 2) * g.line.coords.t ^ 2 - 2 * x * y * g.line.coords.t * g.line.coords.r +
        (b - lam - y ^ 2) * g.line.coords.r ^ 2 = 0 := by
    intro g hgp
    have hInc := g.incident
    rw [hgp] at hInc
    unfold Incident Vec3.dot at hInc
    have hW : g.line.coords.s = -(g.line.coords.t * x + g.line.coords.r * y) := by
      apply ExplicitField.eq_of_mul_eq_mul_right hAff
      calc g.line.coords.s * f.point.coords.s
          = (f.point.coords.t * g.line.coords.t + f.point.coords.r * g.line.coords.r +
              f.point.coords.s * g.line.coords.s) -
            (g.line.coords.t * (x * f.point.coords.s) + g.line.coords.r * (y * f.point.coords.s)) := by
              rw [hxMul, hyMul]; ring1
        _ = 0 - (g.line.coords.t * x + g.line.coords.r * y) * f.point.coords.s := by
              rw [hInc]; ring1
        _ = -(g.line.coords.t * x + g.line.coords.r * y) * f.point.coords.s := by ring1
    have hTan := g.tangentInner
    unfold SmoothConic.isTangent SmoothConic.contains SmoothConic.dual P2Line.toDual confocalInner
      Sym3.qform Sym3.bform Sym3.mulVec Sym3.adj Vec3.dot at hTan
    dsimp only at hTan
    have hFac : -((a - lam) * (b - lam)) ≠ 0 :=
      ExplicitField.neg_ne_zero_of_ne_zero (ExplicitField.mul_ne_zero hal hbl)
    apply ExplicitField.eq_zero_of_mul_eq_zero_left hFac
    calc -((a - lam) * (b - lam)) *
          ((a - lam - x ^ 2) * g.line.coords.t ^ 2 - 2 * x * y * g.line.coords.t * g.line.coords.r +
            (b - lam - y ^ 2) * g.line.coords.r ^ 2)
        = -((a - lam) * (b - lam)) *
            ((a - lam) * g.line.coords.t ^ 2 + (b - lam) * g.line.coords.r ^ 2 -
              (-(g.line.coords.t * x + g.line.coords.r * y)) ^ 2) := by ring1
      _ = -((a - lam) * (b - lam)) *
            ((a - lam) * g.line.coords.t ^ 2 + (b - lam) * g.line.coords.r ^ 2 -
              g.line.coords.s ^ 2) := by rw [← hW]
      _ = _ := by rw [← hTan]; ring1
  exact confocal_tangent_quad_equal_spread hTwo a b lam x y ℓ1.t ℓ1.r ℓ2.t ℓ2.r
    hOnC (hQuad f rfl) (hQuad (f.sigma2 hTwo) rfl)

/-- **Wildberger Rational Equal-Spread Reflection Law (spread equality form)**:
for non-isotropic incoming/outgoing tangents at any affine impact point (no normal non-isotropy
hypothesis needed, since `0⁻¹ = 0` when `(2 : K) ≠ 0`), `lineNormalSpread` of the incoming chord
equals `lineNormalSpread` of the reflected chord. -/
theorem confocal_reflection_spread_eq [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a b lam : K} {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (f : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (hAff : f.point.coords.s ≠ 0)
    (hIso1 : f.line.coords.t ^ 2 + f.line.coords.r ^ 2 ≠ 0)
    (hIso2 : (f.sigma2 hTwo).line.coords.t ^ 2 + (f.sigma2 hTwo).line.coords.r ^ 2 ≠ 0) :
    let x := f.point.coords.t / f.point.coords.s
    let y := f.point.coords.r / f.point.coords.s
    let n := confocalNormal a b x y
    let ℓ1 := f.line.coords
    let ℓ2 := (f.sigma2 hTwo).line.coords
    lineNormalSpread ℓ1.t ℓ1.r n.1 n.2 = lineNormalSpread ℓ2.t ℓ2.r n.1 n.2 := by
  intro x y n ℓ1 ℓ2
  by_cases hIsoN : n.1 ^ 2 + n.2 ^ 2 = 0
  · unfold lineNormalSpread
    rw [hIsoN, mul_zero, mul_zero, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
    rw [ExplicitField.inverse_zero_of_two_ne_zero hTwo, mul_zero, mul_zero]
  · have hCross := confocal_reflection_spread_eq_cross hTwo f hAff
    dsimp only at hCross
    unfold lineNormalSpread
    have hD1 : (ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2) ≠ 0 :=
      ExplicitField.mul_ne_zero hIso1 hIsoN
    have hD2 : (ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2) ≠ 0 :=
      ExplicitField.mul_ne_zero hIso2 hIsoN
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero hD1 hD2)
    calc (ℓ1.t * n.1 + ℓ1.r * n.2) ^ 2 / ((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
          (((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
            ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)))
        = ((ℓ1.t * n.1 + ℓ1.r * n.2) ^ 2 / ((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
            ((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2))) *
          ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) := by ring1
      _ = (ℓ1.t * n.1 + ℓ1.r * n.2) ^ 2 * (ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2) := by
            rw [ExplicitField.div_mul_cancel _ hD1]; ring1
      _ = (ℓ2.t * n.1 + ℓ2.r * n.2) ^ 2 * (ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2) := by
            rw [hCross]
      _ = ((ℓ2.t * n.1 + ℓ2.r * n.2) ^ 2 / ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
            ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2))) *
          ((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) := by
            rw [ExplicitField.div_mul_cancel _ hD2]; ring1
      _ = (ℓ2.t * n.1 + ℓ2.r * n.2) ^ 2 / ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
          (((ℓ1.t ^ 2 + ℓ1.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2)) *
            ((ℓ2.t ^ 2 + ℓ2.r ^ 2) * (n.1 ^ 2 + n.2 ^ 2))) := by ring1

/-! ## Poncelet–Birkhoff Periodic Billiard Porism and explicit `n = 3, 4` laws -/

/-- **Poncelet–Birkhoff Periodic Billiard Porism**:
if one billiard trajectory in the confocal ellipse `C` tangent to the confocal caustic `D_λ` is
`n`-periodic, then EVERY billiard trajectory tangent to `D_λ` is `n`-periodic! -/
theorem billiard_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a b lam : K} {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (q₁ q₂ : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) (n : Nat) :
    (q₁.iterateStep hTwo n).Eq q₁ ↔ (q₂.iterateStep hTwo n).Eq q₂ :=
  poncelet_porism hTwo hSm q₁ q₂ n

/-- Exact algebraic period-3 billiard law on confocal conics:
`ponceletDivPoly ... 3 = 0 ↔ (a b - (a + b) λ)² = 4 a b (a - λ)(b - λ)`. -/
theorem confocal_billiard_three_iff {a b lam : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) :
    ponceletDivPoly (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) hSm 3 = 0 ↔
      (a * b - (a + b) * lam) ^ 2 = 4 * a * b * (a - lam) * (b - lam) := by
  refine Iff.trans (ponceletDivPoly_three_eq_zero_iff
    (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) hSm) ?_
  rw [confocal_pencilA1, confocal_pencilA2]
  set p := a - lam
  set q := b - lam
  have hpq2 : p ^ 2 * q ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hal)
      (ExplicitField.square_nonzero_of_nonzero hbl)
  have hDiff : (4 * (b / q * (a / p) * (1 + b / q + a / p)) -
        (b / q + a / p + b / q * (a / p)) ^ 2) * (p ^ 2 * q ^ 2) =
      4 * a * b * p * q - (a * b - (a + b) * lam) ^ 2 := by
    have h1 : (b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2) =
        a * b * (p * q + b * p + a * q) := by
      calc (b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2)
          = (b / q * q) * (a / p * p) * (p * q + (b / q * q) * p + (a / p * p) * q) := by ring1
        _ = b * a * (p * q + b * p + a * q) := by
              rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
        _ = a * b * (p * q + b * p + a * q) := by ring1
    have h2 : (b / q + a / p + b / q * (a / p)) * (p * q) = b * p + a * q + a * b := by
      calc (b / q + a / p + b / q * (a / p)) * (p * q)
          = (b / q * q) * p + (a / p * p) * q + (b / q * q) * (a / p * p) := by ring1
        _ = b * p + a * q + b * a := by
              rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
        _ = b * p + a * q + a * b := by ring1
    calc (4 * (b / q * (a / p) * (1 + b / q + a / p)) -
            (b / q + a / p + b / q * (a / p)) ^ 2) * (p ^ 2 * q ^ 2)
        = 4 * ((b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2)) -
          ((b / q + a / p + b / q * (a / p)) * (p * q)) ^ 2 := by ring1
      _ = 4 * (a * b * (p * q + b * p + a * q)) - (b * p + a * q + a * b) ^ 2 := by rw [h1, h2]
      _ = 4 * a * b * p * q - (a * b - (a + b) * lam) ^ 2 := by dsimp only [p, q]; ring1
  constructor
  · intro hEq
    have h0 : 4 * a * b * p * q - (a * b - (a + b) * lam) ^ 2 = 0 := by
      rw [← hDiff, hEq]; ring1
    calc (a * b - (a + b) * lam) ^ 2
        = 4 * a * b * p * q - (4 * a * b * p * q - (a * b - (a + b) * lam) ^ 2) := by ring1
      _ = 4 * a * b * p * q - 0 := by rw [h0]
      _ = 4 * a * b * (a - lam) * (b - lam) := by dsimp only [p, q]; ring1
  · intro hEq
    have h0 : (4 * (b / q * (a / p) * (1 + b / q + a / p)) -
        (b / q + a / p + b / q * (a / p)) ^ 2) * (p ^ 2 * q ^ 2) = 0 := by
      rw [hDiff]; dsimp only [p, q]; rw [hEq]; ring1
    have hSub := ExplicitField.eq_zero_of_mul_eq_zero_right hpq2 h0
    calc 4 * (b / q * (a / p) * (1 + b / q + a / p))
        = (4 * (b / q * (a / p) * (1 + b / q + a / p)) -
            (b / q + a / p + b / q * (a / p)) ^ 2) +
          (b / q + a / p + b / q * (a / p)) ^ 2 := by ring1
      _ = 0 + (b / q + a / p + b / q * (a / p)) ^ 2 := by rw [hSub]
      _ = (b / q + a / p + b / q * (a / p)) ^ 2 := by ring1

/-- Exact algebraic period-4 billiard law on confocal conics:
`ponceletDivPoly ... 4 = 0 ↔ (a b - (a + b) λ)(a b - (a - b) λ)(a b + (a - b) λ) = 0`.
In particular, the elliptic caustic `1/λ = 1/a + 1/b` (`λ (a + b) = a b`) gives a 4-periodic
billiard porism for every starting launch point! -/
theorem confocal_billiard_four_iff (hTwo : (2 : K) ≠ 0) {a b lam : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) :
    ponceletDivPoly (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) hSm 4 = 0 ↔
      (a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam) = 0 := by
  refine Iff.trans (ponceletDivPoly_four_eq_zero_iff hTwo
    (confocalOuter a b ha hb) (confocalInner a b lam hal hbl) hSm) ?_
  rw [confocal_pencilA1, confocal_pencilA2, confocal_pencilA3]
  set p := a - lam
  set q := b - lam
  have hpq3 : p ^ 3 * q ^ 3 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hal 3)
      (ExplicitField.pow_ne_zero_of_ne_zero hbl 3)
  have hMul : (8 * ((b / q) ^ 2 * (a / p) ^ 2) -
        4 * (b / q + a / p + b / q * (a / p)) * (b / q * (a / p) * (1 + b / q + a / p)) +
        (b / q + a / p + b / q * (a / p)) ^ 3) * (p ^ 3 * q ^ 3) =
      -((a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam)) := by
    have h1 : (b / q + a / p + b / q * (a / p)) * (p * q) = b * p + a * q + a * b := by
      calc (b / q + a / p + b / q * (a / p)) * (p * q)
          = (b / q * q) * p + (a / p * p) * q + (b / q * q) * (a / p * p) := by ring1
        _ = b * p + a * q + b * a := by
              rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
        _ = b * p + a * q + a * b := by ring1
    have h2 : (b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2) =
        a * b * (p * q + b * p + a * q) := by
      calc (b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2)
          = (b / q * q) * (a / p * p) * (p * q + (b / q * q) * p + (a / p * p) * q) := by ring1
        _ = b * a * (p * q + b * p + a * q) := by
              rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
        _ = a * b * (p * q + b * p + a * q) := by ring1
    have h3 : ((b / q) ^ 2 * (a / p) ^ 2) * (p ^ 2 * q ^ 2) = a ^ 2 * b ^ 2 := by
      calc ((b / q) ^ 2 * (a / p) ^ 2) * (p ^ 2 * q ^ 2)
          = (b / q * q) ^ 2 * (a / p * p) ^ 2 := by ring1
        _ = b ^ 2 * a ^ 2 := by
              rw [ExplicitField.div_mul_cancel _ hbl, ExplicitField.div_mul_cancel _ hal]
        _ = a ^ 2 * b ^ 2 := by ring1
    calc (8 * ((b / q) ^ 2 * (a / p) ^ 2) -
            4 * (b / q + a / p + b / q * (a / p)) * (b / q * (a / p) * (1 + b / q + a / p)) +
            (b / q + a / p + b / q * (a / p)) ^ 3) * (p ^ 3 * q ^ 3)
        = 8 * (((b / q) ^ 2 * (a / p) ^ 2) * (p ^ 2 * q ^ 2)) * (p * q) -
          4 * ((b / q + a / p + b / q * (a / p)) * (p * q)) *
            ((b / q * (a / p) * (1 + b / q + a / p)) * (p ^ 2 * q ^ 2)) +
          ((b / q + a / p + b / q * (a / p)) * (p * q)) ^ 3 := by ring1
      _ = 8 * (a ^ 2 * b ^ 2) * (p * q) -
          4 * (b * p + a * q + a * b) * (a * b * (p * q + b * p + a * q)) +
          (b * p + a * q + a * b) ^ 3 := by rw [h1, h2, h3]
      _ = -((a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam)) := by
            dsimp only [p, q]; ring1
  constructor
  · intro h0
    have hNeg : -((a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam)) = 0 := by
      rw [← hMul, h0, zero_mul]
    calc (a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam)
        = -(-((a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam))) := by ring1
      _ = -0 := by rw [hNeg]
      _ = 0 := by ring1
  · intro h0
    apply ExplicitField.eq_zero_of_mul_eq_zero_right hpq3
    rw [hMul, h0]; ring1

/-- **Period-3 Confocal Billiard Porism**: every billiard trajectory in `confocalOuter a b`
tangent to `confocalInner a b lam` is 3-periodic iff `(a b - (a + b) λ)² = 4 a b (a - λ)(b - λ)`. -/
theorem confocal_billiard_three_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0) {a b lam : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (q : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) :
    (q.iterateStep hTwo 3).Eq q ↔
      (a * b - (a + b) * lam) ^ 2 = 4 * a * b * (a - lam) * (b - lam) :=
  Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 3) (confocal_billiard_three_iff hSm)

/-- **Period-4 Confocal Billiard Porism**: every billiard trajectory in `confocalOuter a b`
tangent to `confocalInner a b lam` is 4-periodic iff
`(a b - (a + b) λ)(a b - (a - b) λ)(a b + (a - b) λ) = 0`. -/
theorem confocal_billiard_four_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0) {a b lam : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (q : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) :
    (q.iterateStep hTwo 4).Eq q ↔
      (a * b - (a + b) * lam) * (a * b - (a - b) * lam) * (a * b + (a - b) * lam) = 0 :=
  Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 4) (confocal_billiard_four_iff hTwo hSm)

/-- **Classical 4-Periodic Elliptic-Caustic Corollary**: whenever `1/λ = 1/a + 1/b`
(i.e. `(a + b) λ = a b`), every confocal billiard trajectory tangent to `D_λ` closes in 4 bounces. -/
theorem confocal_billiard_four_elliptic_caustic [DecidableEq K] (hTwo : (2 : K) ≠ 0) {a b lam : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hal : a - lam ≠ 0} {hbl : b - lam ≠ 0}
    (hSm : PencilSmooth (confocalOuter a b ha hb) (confocalInner a b lam hal hbl))
    (hCaustic : (a + b) * lam = a * b)
    (q : PonceletFlag (confocalOuter a b ha hb) (confocalInner a b lam hal hbl)) :
    (q.iterateStep hTwo 4).Eq q :=
  (confocal_billiard_four_porism hTwo hSm q).mpr (by rw [hCaustic]; ring1)

end

end Purelib.Geometry.Poncelet
