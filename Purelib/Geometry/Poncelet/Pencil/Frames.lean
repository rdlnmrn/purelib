module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
import Purelib.Geometry.Projective.Plane.Parametrization
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity


/-!
# Canonical 2-point and 3-point frames for Poncelet pencils

Defines `PencilState`, `OrientedPencilConic`, projective ratio helpers, canonical-frame
polynomial identities, and explicit 2-point and 3-point conic frames.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]


/-! ## Projective ratio helper and cross-product adjugate law -/

/-- Extract the scalar ratio `c` from `u = c • v` (`v ≠ 0`) by checking `v.t`, `v.r`, `v.s`. -/
@[expose] def vecRatio [DecidableEq K] (u v : Vec3 K) : K :=
  if v.t ≠ 0 then u.t / v.t
  else if v.r ≠ 0 then u.r / v.r
  else u.s / v.s

/-- If `u = c • v` and `v ≠ 0`, then `vecRatio u v = c`. -/
theorem vecRatio_of_scale [DecidableEq K] {u v : Vec3 K} {c : K}
    (hv : v ≠ Vec3.zero) (h : u = Vec3.scale c v) : vecRatio u v = c := by
  have hEq : u.t = c * v.t ∧ u.r = c * v.r ∧ u.s = c * v.s := by
    rw [h]; exact ⟨rfl, rfl, rfl⟩
  unfold vecRatio
  by_cases ht : v.t ≠ 0
  · rw [ite_eq_left ht, hEq.1]
    apply ExplicitField.eq_of_mul_eq_mul_right ht
    rw [ExplicitField.div_mul_cancel _ ht]
  · rw [ite_eq_right ht]
    by_cases hr : v.r ≠ 0
    · rw [ite_eq_left hr, hEq.2.1]
      apply ExplicitField.eq_of_mul_eq_mul_right hr
      rw [ExplicitField.div_mul_cancel _ hr]
    · rw [ite_eq_right hr, hEq.2.2]
      have hs : v.s ≠ 0 := by
        intro hs0; apply hv
        have ht0 : v.t = 0 := by by_cases h0 : v.t = 0; exact h0; exact False.elim (ht h0)
        have hr0 : v.r = 0 := by by_cases h0 : v.r = 0; exact h0; exact False.elim (hr h0)
        exact Vec3.ext ht0 hr0 hs0
      apply ExplicitField.eq_of_mul_eq_mul_right hs
      rw [ExplicitField.div_mul_cancel _ hs]

/-- If `u = c • v` for some `c` and `v ≠ 0`, then `u = (vecRatio u v) • v`. -/
private theorem scale_vecRatio_eq [DecidableEq K] {u v : Vec3 K} (hv : v ≠ Vec3.zero)
    (hPar : ∃ c : K, u = Vec3.scale c v) : u = Vec3.scale (vecRatio u v) v := by
  rcases hPar with ⟨c, hc⟩
  rw [vecRatio_of_scale hv hc]; exact hc

/-- Scalar cancellation for nonzero vectors: `a • v = b • v` with `v ≠ 0` implies `a = b`. -/
theorem eq_of_scale_eq [DecidableEq K] {a b : K} {v : Vec3 K}
    (hv : v ≠ Vec3.zero) (h : Vec3.scale a v = Vec3.scale b v) : a = b := by
  have hSub : Vec3.scale (a - b) v = Vec3.zero := by
    have h1 : a * v.t = b * v.t := congrArg Vec3.t h
    have h2 : a * v.r = b * v.r := congrArg Vec3.r h
    have h3 : a * v.s = b * v.s := congrArg Vec3.s h
    unfold Vec3.scale Vec3.zero
    exact Vec3.ext (by calc (a - b) * v.t = a * v.t - b * v.t := by ring1
      _ = b * v.t - b * v.t := by rw [h1]
      _ = 0 := by ring1)
      (by calc (a - b) * v.r = a * v.r - b * v.r := by ring1
        _ = b * v.r - b * v.r := by rw [h2]
        _ = 0 := by ring1)
      (by calc (a - b) * v.s = a * v.s - b * v.s := by ring1
        _ = b * v.s - b * v.s := by rw [h3]
        _ = 0 := by ring1)
  by_cases hab : a = b
  · exact hab
  · exact False.elim (scale_ne_zero (ExplicitField.sub_ne_zero_of_ne hab) hv hSub)

/-- Helper: two vectors with vanishing cross product (and second nonzero) are proportional. -/
theorem exists_scale_of_cross_eq_zero [DecidableEq K] {u v : Vec3 K}
    (hv : v ≠ Vec3.zero) (hCross : Vec3.cross u v = Vec3.zero) :
    ∃ c : K, u = Vec3.scale c v := by
  have h1 : u.r * v.s - v.r * u.s = 0 := congrArg Vec3.t hCross
  have h2 : u.s * v.t - v.s * u.t = 0 := congrArg Vec3.r hCross
  have h3 : u.t * v.r - v.t * u.r = 0 := congrArg Vec3.s hCross
  by_cases ht : v.t ≠ 0
  · refine ⟨u.t / v.t, Vec3.ext ?_ ?_ ?_⟩
    · exact (ExplicitField.div_mul_cancel _ ht).symm
    · apply ExplicitField.eq_of_mul_eq_mul_right ht
      calc u.r * v.t = u.t * v.r - (u.t * v.r - v.t * u.r) := by ring1
        _ = u.t * v.r - 0 := by rw [h3]
        _ = (u.t / v.t * v.t) * v.r := by rw [ExplicitField.div_mul_cancel _ ht]; ring1
        _ = u.t / v.t * v.r * v.t := by ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right ht
      calc u.s * v.t = u.t * v.s + (u.s * v.t - v.s * u.t) := by ring1
        _ = u.t * v.s + 0 := by rw [h2]
        _ = (u.t / v.t * v.t) * v.s := by rw [ExplicitField.div_mul_cancel _ ht]; ring1
        _ = u.t / v.t * v.s * v.t := by ring1
  · have ht0 : v.t = 0 := by by_cases h0 : v.t = 0; exact h0; exact False.elim (ht h0)
    by_cases hr : v.r ≠ 0
    · refine ⟨u.r / v.r, Vec3.ext ?_ ?_ ?_⟩
      · have hut : u.t * v.r = 0 := by
          rw [ht0] at h3; calc u.t * v.r = u.t * v.r - 0 * u.r := by ring1
            _ = 0 := h3
        unfold Vec3.scale; dsimp only
        rw [ExplicitField.eq_zero_of_mul_eq_zero_right hr hut, ht0]; ring1
      · exact (ExplicitField.div_mul_cancel _ hr).symm
      · apply ExplicitField.eq_of_mul_eq_mul_right hr
        calc u.s * v.r = u.r * v.s - (u.r * v.s - v.r * u.s) := by ring1
          _ = u.r * v.s - 0 := by rw [h1]
          _ = (u.r / v.r * v.r) * v.s := by rw [ExplicitField.div_mul_cancel _ hr]; ring1
          _ = u.r / v.r * v.s * v.r := by ring1
    · have hr0 : v.r = 0 := by by_cases h0 : v.r = 0; exact h0; exact False.elim (hr h0)
      have hs : v.s ≠ 0 := fun hs0 => hv (Vec3.ext ht0 hr0 hs0)
      refine ⟨u.s / v.s, Vec3.ext ?_ ?_ ?_⟩
      · have hut : u.t * v.s = 0 := by
          rw [ht0] at h2; calc u.t * v.s = -(u.s * 0 - v.s * u.t) := by ring1
            _ = -0 := by rw [h2]
            _ = 0 := by ring1
        unfold Vec3.scale; dsimp only
        rw [ExplicitField.eq_zero_of_mul_eq_zero_right hs hut, ht0]; ring1
      · have hur : u.r * v.s = 0 := by
          rw [hr0] at h1; calc u.r * v.s = u.r * v.s - 0 * u.s := by ring1
            _ = 0 := h1
        unfold Vec3.scale; dsimp only
        rw [ExplicitField.eq_zero_of_mul_eq_zero_right hs hur, hr0]; ring1
      · exact (ExplicitField.div_mul_cancel _ hs).symm

/-- For any symmetric `3 × 3` matrix `D`, nonzero point `P`, and nonzero tangent line `ℓ`
(`P · ℓ = 0`, `ℓᵀ D.adj ℓ = 0`), the cross product `P × (D.adj ℓ)` is proportional to `ℓ`
with scalar `μ = vecRatio (P × (D.adj ℓ)) ℓ` satisfying `μ² = -D.det * D.qform P`! -/
theorem cross_adj_mulVec_prop [DecidableEq K] (D : Sym3 K) (P ℓ : Vec3 K)
    (hP : P ≠ Vec3.zero) (hℓ : ℓ ≠ Vec3.zero)
    (hInc : Vec3.dot P ℓ = 0) (hTan : D.adj.qform ℓ = 0) :
    let cr := Vec3.cross P (D.adj.mulVec ℓ)
    cr = Vec3.scale (vecRatio cr ℓ) ℓ ∧
      (vecRatio cr ℓ) ^ 2 = -(D.det * D.qform P) := by
  intro cr
  have hPar : ∃ c : K, cr = Vec3.scale c ℓ := by
    apply exists_scale_of_cross_eq_zero hℓ
    have hId : Vec3.cross (Vec3.cross P (D.adj.mulVec ℓ)) ℓ =
        Vec3.sub (Vec3.scale (Vec3.dot P ℓ) (D.adj.mulVec ℓ))
          (Vec3.scale (D.adj.qform ℓ) P) := by
      unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [show cr = Vec3.cross P (D.adj.mulVec ℓ) from rfl, hId, hInc, hTan]
    unfold Vec3.sub Vec3.scale Vec3.zero
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hEq := scale_vecRatio_eq hℓ hPar
  refine ⟨hEq, ?_⟩
  set μ := vecRatio cr ℓ
  set w := pickNonPerpBasis P
  have hPwNe : Vec3.dot P w ≠ 0 := dot_pickNonPerpBasis_ne_zero hP
  set Q := Vec3.cross ℓ w
  have hPQ : Vec3.cross P Q = Vec3.scale (Vec3.dot P w) ℓ := by
    have hBac : Vec3.cross P (Vec3.cross ℓ w) =
        Vec3.sub (Vec3.scale (Vec3.dot P w) ℓ) (Vec3.scale (Vec3.dot P ℓ) w) := by
      unfold Vec3.cross Vec3.sub Vec3.scale Vec3.dot
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    dsimp only [Q]; rw [hBac, hInc]
    unfold Vec3.sub Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hStep1 : Vec3.sub (Vec3.scale (D.bform P Q) (D.mulVec P))
      (Vec3.scale (D.qform P) (D.mulVec Q)) =
      Vec3.scale (Vec3.dot P w * μ) ℓ := by
    have hTrip : Vec3.cross P (Vec3.cross (D.mulVec P) (D.mulVec Q)) =
        Vec3.sub (Vec3.scale (D.bform P Q) (D.mulVec P))
          (Vec3.scale (D.qform P) (D.mulVec Q)) := by
      unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [← hTrip, Sym3.cross_mulVec, hPQ, Sym3.mulVec_scale, cross_scale_right]
    change Vec3.scale (Vec3.dot P w) cr = Vec3.scale (Vec3.dot P w * μ) ℓ
    rw [hEq, Vec3.scale_scale]
  have hStep2 := congrArg (fun v => Vec3.cross P (D.adj.mulVec v)) hStep1
  rw [Sym3.mulVec_sub, Sym3.mulVec_scale, Sym3.mulVec_scale, Sym3.adj_mulVec_mulVec,
    Sym3.adj_mulVec_mulVec, Sym3.mulVec_scale, cross_scale_right] at hStep2
  have hCrossSub : Vec3.cross P (Vec3.sub (Vec3.scale (D.bform P Q) (Vec3.scale D.det P))
      (Vec3.scale (D.qform P) (Vec3.scale D.det Q))) =
      Vec3.scale (-(Vec3.dot P w * (D.det * D.qform P))) ℓ := by
    have hLin : ∀ (a b : K) (u v : Vec3 K),
        Vec3.cross P (Vec3.sub (Vec3.scale a u) (Vec3.scale b v)) =
          Vec3.sub (Vec3.scale a (Vec3.cross P u)) (Vec3.scale b (Vec3.cross P v)) := by
      intro a b u v; unfold Vec3.cross Vec3.sub Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hLin, cross_scale_right, cross_scale_right, cross_self, hPQ]
    unfold Vec3.sub Vec3.scale Vec3.zero
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hCrossSub] at hStep2
  have hRHS : Vec3.scale (Vec3.dot P w * μ) (Vec3.cross P (D.adj.mulVec ℓ)) =
      Vec3.scale (Vec3.dot P w * μ ^ 2) ℓ := by
    change Vec3.scale (Vec3.dot P w * μ) cr = _
    rw [hEq, Vec3.scale_scale]
    exact congrArg (fun c => Vec3.scale c ℓ) (by ring1)
  rw [hRHS] at hStep2
  have hScEq := eq_of_scale_eq hℓ hStep2
  apply ExplicitField.eq_of_mul_eq_mul_left hPwNe
  calc Vec3.dot P w * μ ^ 2 = -(Vec3.dot P w * (D.det * D.qform P)) := hScEq.symm
    _ = Vec3.dot P w * -(D.det * D.qform P) := by ring1

/-- For two distinct points `P, Q` on a smooth conic `C`, `C.mat.bform P Q ≠ 0`. -/
theorem bform_ne_zero_of_ne [DecidableEq K] (C : SmoothConic K) {P Q : P2Point K}
    (hP : C.contains P) (hQ : C.contains Q) (hNe : ¬ P.Eq Q) :
    C.mat.bform P.coords Q.coords ≠ 0 := by
  intro h0
  have hCrossNe : Vec3.cross P.coords Q.coords ≠ Vec3.zero := fun hZ =>
    hNe ((projEq_iff_cross_eq_zero P.nonzero Q.nonzero).mpr hZ)
  -- Then C.mat.adj.qform (P × Q) = 0, AND (C.mat P) × (C.mat Q) = C.mat.adj (P × Q) ≠ 0;
  -- yet both C.mat P and C.mat Q are orthogonal to both P and Q, so they are parallel to P × Q!
  have hDotPP : Vec3.dot P.coords (C.mat.mulVec P.coords) = 0 := hP
  have hDotQP : Vec3.dot Q.coords (C.mat.mulVec P.coords) = 0 := by
    have : Vec3.dot Q.coords (C.mat.mulVec P.coords) = C.mat.bform P.coords Q.coords := by
      unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [this, h0]
  have hDotPQ : Vec3.dot P.coords (C.mat.mulVec Q.coords) = 0 := h0
  have hDotQQ : Vec3.dot Q.coords (C.mat.mulVec Q.coords) = 0 := hQ
  have hAPNe : C.mat.mulVec P.coords ≠ Vec3.zero := by
    intro hZ
    have hDet := Sym3.adj_mulVec_mulVec C.mat P.coords
    rw [hZ] at hDet
    have hZ0 : C.mat.adj.mulVec Vec3.zero = Vec3.zero := by
      unfold Sym3.mulVec Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hZ0] at hDet
    exact scale_ne_zero C.det_ne_zero P.nonzero hDet.symm
  have hAQNe : C.mat.mulVec Q.coords ≠ Vec3.zero := by
    intro hZ
    have hDet := Sym3.adj_mulVec_mulVec C.mat Q.coords
    rw [hZ] at hDet
    have hZ0 : C.mat.adj.mulVec Vec3.zero = Vec3.zero := by
      unfold Sym3.mulVec Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hZ0] at hDet
    exact scale_ne_zero C.det_ne_zero Q.nonzero hDet.symm
  rcases projEq_cross_of_dot_zero hCrossNe hAPNe hDotPP hDotQP with ⟨c1, _, hc1⟩
  rcases projEq_cross_of_dot_zero hCrossNe hAQNe hDotPQ hDotQQ with ⟨c2, _, hc2⟩
  have hCrZ : Vec3.cross (C.mat.mulVec P.coords) (C.mat.mulVec Q.coords) = Vec3.zero := by
    rw [hc1, hc2, cross_scale_left, cross_scale_right, cross_self]
    unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [Sym3.cross_mulVec] at hCrZ
  have hAdjDet : C.mat.adj.det ≠ 0 := by
    rw [Sym3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero C.det_ne_zero
  have hZ := congrArg C.mat.adj.adj.mulVec hCrZ
  rw [Sym3.adj_mulVec_mulVec] at hZ
  have hZ0 : C.mat.adj.adj.mulVec Vec3.zero = Vec3.zero := by
    unfold Sym3.mulVec Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hZ0] at hZ
  exact scale_ne_zero hAdjDet hCrossNe hZ

/-! ## `PencilState`, `OrientedPencilConic`, and canonical 2-point / 3-point frames -/

set_option genInjectivity false in
/-- An oriented state `(P, η)` on the intrinsic double cover of `C` branched at `C ∩ D`:
a point `P ∈ C` together with a signed square root `η` of `tangentDisc D P = -det(B) · (Pᵀ B P)`,
homogeneous of degree `1` in `P`. -/
structure PencilState (C D : SmoothConic K) where
  /-- Point `P ∈ C`. -/ point : P2Point K
  /-- Oriented tangent-discriminant root `η` (`η² = -det(B) · Pᵀ B P`). -/ eta : K
  /-- `P` lies on the outer conic `C`. -/ onOuter : C.contains point
  /-- `η² = tangentDisc D P`. -/ eta_sq : eta ^ 2 = PonceletFlag.tangentDisc D point

constructive_injectivity PencilState

/-- Projective equivalence of two `PencilState`s: `P₁ = c • P₂` and `η₁ = c * η₂` (`c ≠ 0`). -/
@[expose] def PencilState.Eq {C D : SmoothConic K} (s₁ s₂ : PencilState C D) : Prop :=
  ∃ c : K, c ≠ 0 ∧ s₁.point.coords = Vec3.scale c s₂.point.coords ∧ s₁.eta = c * s₂.eta

/-- Reflexivity of `PencilState.Eq`. -/
theorem PencilState.Eq.refl {C D : SmoothConic K} (s : PencilState C D) : s.Eq s :=
  ⟨1, by intro h1; exact C.det_ne_zero (by rw [← mul_one C.mat.det, h1, mul_zero]),
    (scale_one _).symm, (one_mul _).symm⟩

/-- Symmetry of `PencilState.Eq`. -/
theorem PencilState.Eq.symm {C D : SmoothConic K} {s₁ s₂ : PencilState C D} (h : s₁.Eq s₂) :
    s₂.Eq s₁ := by
  rcases h with ⟨c, hc, hP, hE⟩
  refine ⟨c⁻¹, ExplicitField.inv_ne_zero hc, ?_, ?_⟩
  · rw [hP, Vec3.scale_scale, mul_comm c⁻¹ c, ExplicitField.mul_inv_cancel _ hc, scale_one]
  · rw [hE, ← mul_assoc, mul_comm c⁻¹ c, ExplicitField.mul_inv_cancel _ hc, one_mul]

/-- Transitivity of `PencilState.Eq`. -/
theorem PencilState.Eq.trans {C D : SmoothConic K} {s₁ s₂ s₃ : PencilState C D}
    (h₁ : s₁.Eq s₂) (h₂ : s₂.Eq s₃) : s₁.Eq s₃ := by
  rcases h₁ with ⟨c₁, hc₁, hP₁, hE₁⟩
  rcases h₂ with ⟨c₂, hc₂, hP₂, hE₂⟩
  refine ⟨c₁ * c₂, ExplicitField.mul_ne_zero hc₁ hc₂, ?_, ?_⟩
  · rw [hP₁, hP₂, Vec3.scale_scale]
  · rw [hE₁, hE₂]; ring1

/-- Sheet-flip involution `s.neg = (P, -η)` on `PencilState C D`. -/
@[expose] def PencilState.neg {C D : SmoothConic K} (s : PencilState C D) : PencilState C D where
  point := s.point
  eta := -s.eta
  onOuter := s.onOuter
  eta_sq := by calc (-s.eta) ^ 2 = s.eta ^ 2 := by ring1
    _ = PonceletFlag.tangentDisc D s.point := s.eta_sq

/-- `s.neg.neg = s`. -/
theorem PencilState.neg_neg {C D : SmoothConic K} (s : PencilState C D) : s.neg.neg = s := by
  cases s; dsimp only [PencilState.neg]; congr 1; ring1

set_option genInjectivity false in
/-- An oriented smooth conic `D_λ = λ A + B` in the smooth pencil `(C, D)`, represented by an
affine point `P_λ = (x, y)` on `pencilCurve C D hSm` with `y ≠ 0` (`λ = x / a₃`,
`r = y / a₃` satisfying `r² = det(D_λ) / det(B) ≠ 0`). -/
structure OrientedPencilConic (C D : SmoothConic K) (hSm : PencilSmooth C D) where
  /-- `x`-coordinate `a₃ λ` on `pencilCurve C D hSm`. -/ x : K
  /-- `y`-coordinate `a₃ r` on `pencilCurve C D hSm` (`y ≠ 0`). -/ y : K
  /-- `(x, y)` lies on `pencilCurve C D hSm`. -/ onCurve : y ^ 2 = (pencilCurve C D hSm).evalCubic x
  /-- Smoothness condition `y ≠ 0` (ensuring `det(λ A + B) ≠ 0`). -/ y_ne_zero : y ≠ 0

constructive_injectivity OrientedPencilConic

/-- Associated point `P_λ = (x, y)` on `pencilCurve C D hSm`. -/
@[expose] def OrientedPencilConic.toPoint {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : Point (pencilCurve C D hSm) :=
  .affine op.x op.y op.onCurve

/-- Pencil parameter `λ = x / pencilA3 C D`. -/
@[expose] def OrientedPencilConic.lam {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : K :=
  op.x / pencilA3 C D

/-- Orientation ratio `r = y / pencilA3 C D` (`r² = det(λ A + B) / det(B)`). -/
@[expose] def OrientedPencilConic.ratio {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : K :=
  op.y / pencilA3 C D

/-- `op.ratio ≠ 0`. -/
theorem OrientedPencilConic.ratio_ne_zero {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : op.ratio ≠ 0 :=
  ExplicitField.div_ne_zero op.y_ne_zero (pencilA3_ne_zero C D)

/-- Determinant identity `det(λ A + B) = det(B) * ratio²` for any `OrientedPencilConic`. -/
theorem OrientedPencilConic.det_eq {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) :
    (Sym3.pencil op.lam C.mat D.mat).det = D.mat.det * op.ratio ^ 2 := by
  have ha3 := pencilA3_ne_zero C D
  have ha3Sq : pencilA3 C D ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero ha3
  have hLam : op.lam * pencilA3 C D = op.x := ExplicitField.div_mul_cancel _ ha3
  have hRat : op.ratio * pencilA3 C D = op.y := ExplicitField.div_mul_cancel _ ha3
  have hOn := op.onCurve
  unfold WeierstrassCurve.evalCubic pencilCurve at hOn; dsimp only at hOn
  have hDet : (Sym3.pencil op.lam C.mat D.mat).det =
      D.mat.det * (1 + pencilA1 C D * op.lam + pencilA2 C D * op.lam ^ 2 +
        pencilA3 C D * op.lam ^ 3) := by
    rw [pencil_det_eq]
    unfold pencilDelta0 pencilA1 pencilA2 pencilA3
    have h1 : pencilDelta1 C.mat D.mat / D.mat.det * D.mat.det = pencilDelta1 C.mat D.mat :=
      ExplicitField.div_mul_cancel _ D.det_ne_zero
    have h2 : pencilDelta2 C.mat D.mat / D.mat.det * D.mat.det = pencilDelta2 C.mat D.mat :=
      ExplicitField.div_mul_cancel _ D.det_ne_zero
    have h3 : pencilDelta3 C.mat D.mat / D.mat.det * D.mat.det = pencilDelta3 C.mat D.mat :=
      ExplicitField.div_mul_cancel _ D.det_ne_zero
    calc D.mat.det + pencilDelta1 C.mat D.mat * op.lam + pencilDelta2 C.mat D.mat * op.lam ^ 2 +
          pencilDelta3 C.mat D.mat * op.lam ^ 3
        = D.mat.det + (pencilDelta1 C.mat D.mat / D.mat.det * D.mat.det) * op.lam +
          (pencilDelta2 C.mat D.mat / D.mat.det * D.mat.det) * op.lam ^ 2 +
          (pencilDelta3 C.mat D.mat / D.mat.det * D.mat.det) * op.lam ^ 3 := by rw [h1, h2, h3]
      _ = _ := by ring1
  rw [hDet]
  congr 1
  apply ExplicitField.eq_of_mul_eq_mul_right ha3Sq
  calc (1 + pencilA1 C D * op.lam + pencilA2 C D * op.lam ^ 2 + pencilA3 C D * op.lam ^ 3) *
        pencilA3 C D ^ 2
      = (op.lam * pencilA3 C D) ^ 3 + pencilA2 C D * (op.lam * pencilA3 C D) ^ 2 +
        pencilA1 C D * pencilA3 C D * (op.lam * pencilA3 C D) + pencilA3 C D ^ 2 := by ring1
    _ = op.x ^ 3 + pencilA2 C D * op.x ^ 2 + pencilA1 C D * pencilA3 C D * op.x +
        pencilA3 C D ^ 2 := by rw [hLam]
    _ = op.y ^ 2 := hOn.symm
    _ = (op.ratio * pencilA3 C D) ^ 2 := by rw [hRat]
    _ = op.ratio ^ 2 * pencilA3 C D ^ 2 := by ring1

/-- Smooth conic `D_λ = λ A + B` associated to an `OrientedPencilConic`. -/
@[expose] def OrientedPencilConic.conic {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : SmoothConic K :=
  ⟨Sym3.pencil op.lam C.mat D.mat, by
    rw [op.det_eq]
    exact ExplicitField.mul_ne_zero D.det_ne_zero
      (ExplicitField.square_nonzero_of_nonzero op.ratio_ne_zero)⟩

/-- Base oriented conic `D = 0 • A + B` corresponding to `pencilPoint C D hSm = (0, a₃)`. -/
@[expose] def OrientedPencilConic.base (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    OrientedPencilConic C D hSm where
  x := 0
  y := pencilA3 C D
  onCurve := by unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; ring1
  y_ne_zero := pencilA3_ne_zero C D

/-- Reversed orientation `-P_λ = (x, -y)` of the same conic `D_λ`. -/
@[expose] def OrientedPencilConic.neg {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) : OrientedPencilConic C D hSm where
  x := op.x
  y := -op.y
  onCurve := by calc (-op.y) ^ 2 = op.y ^ 2 := by ring1
    _ = (pencilCurve C D hSm).evalCubic op.x := op.onCurve
  y_ne_zero := ExplicitField.neg_ne_zero_of_ne_zero op.y_ne_zero

/-! ## Canonical-frame polynomial identities (zero-denominator `ring1` cores) -/

/-- In the canonical frame `A = stdJPos`, `P₁ = [1,0,0]`, `P₂ = [0,0,1]`, the chord point
`Q₁₂ = (a₃ λ₁₂, a₃ r₁₂)` lies on `pencilCurve (stdJPos) B`. -/
theorem canon_chord_onCurve (b00 b01 b02 b11 b12 b22 e1 e2 : K)
    (hDet : (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ≠ 0)
    (he1 : e1 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b00))
    (he2 : e2 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b22)) :
    let B : Sym3 K := ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩
    let d := B.det
    let a1 := pencilDelta1 (stdJPos K) B / d
    let a2 := pencilDelta2 (stdJPos K) B / d
    let a3 := pencilDelta3 (stdJPos K) B / d
    let lam := e1 * e2 / d - b02
    let r := -(e2 * b01 + e1 * b12) / d
    (a3 * r) ^ 2 = (a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2 := by
  intro B d a1 a2 a3 lam r
  have hd6 : d ^ 6 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hDet 6
  have h1 : a1 * d = pencilDelta1 (stdJPos K) B := ExplicitField.div_mul_cancel _ hDet
  have h2 : a2 * d = pencilDelta2 (stdJPos K) B := ExplicitField.div_mul_cancel _ hDet
  have h3 : a3 * d = 2 := by
    dsimp only [a3]; rw [ExplicitField.div_mul_cancel _ hDet]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  have hLam : lam * d = e1 * e2 - b02 * d := by
    dsimp only [lam]; calc (e1 * e2 / d - b02) * d = e1 * e2 / d * d - b02 * d := by ring1
      _ = e1 * e2 - b02 * d := by rw [ExplicitField.div_mul_cancel _ hDet]
  have hR : r * d = -(e2 * b01 + e1 * b12) := ExplicitField.div_mul_cancel _ hDet
  have hD1 : pencilDelta1 (stdJPos K) B = 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) := by
    unfold pencilDelta1 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have hD2 : pencilDelta2 (stdJPos K) B = 4 * b02 - b11 := by
    unfold pencilDelta2 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have hDetExp : d = b00 * (b11 * b22 - b12 ^ 2) - b01 * (b01 * b22 - b02 * b12) +
      b02 * (b01 * b12 - b02 * b11) := by
    dsimp only [d, B]; unfold Sym3.det; ring1
  have he12Sq : (e1 * e2) ^ 2 = d ^ 2 * b00 * b22 := by
    calc (e1 * e2) ^ 2 = e1 ^ 2 * e2 ^ 2 := by ring1
      _ = -(d * b00) * -(d * b22) := by rw [he1, he2]
      _ = d ^ 2 * b00 * b22 := by ring1
  have hL2 : (lam * d) ^ 2 = d ^ 2 * (b00 * b22 + b02 ^ 2) - 2 * b02 * d * (e1 * e2) := by
    rw [hLam]
    calc (e1 * e2 - b02 * d) ^ 2 = (e1 * e2) ^ 2 - 2 * b02 * d * (e1 * e2) + b02 ^ 2 * d ^ 2 := by ring1
      _ = d ^ 2 * b00 * b22 - 2 * b02 * d * (e1 * e2) + b02 ^ 2 * d ^ 2 := by rw [he12Sq]
      _ = _ := by ring1
  have hL3 : (lam * d) ^ 3 =
      d ^ 2 * (e1 * e2 * (b00 * b22 + 3 * b02 ^ 2) - d * b02 * (3 * b00 * b22 + b02 ^ 2)) := by
    calc (lam * d) ^ 3 = (lam * d) * (lam * d) ^ 2 := by ring1
      _ = (e1 * e2 - b02 * d) * (d ^ 2 * (b00 * b22 + b02 ^ 2) - 2 * b02 * d * (e1 * e2)) := by
            rw [hL2, hLam]
      _ = e1 * e2 * d ^ 2 * (b00 * b22 + 3 * b02 ^ 2) - 2 * b02 * d * (e1 * e2) ^ 2 -
          b02 * d ^ 3 * (b00 * b22 + b02 ^ 2) := by ring1
      _ = e1 * e2 * d ^ 2 * (b00 * b22 + 3 * b02 ^ 2) - 2 * b02 * d * (d ^ 2 * b00 * b22) -
          b02 * d ^ 3 * (b00 * b22 + b02 ^ 2) := by rw [he12Sq]
      _ = _ := by ring1
  apply ExplicitField.eq_of_mul_eq_mul_right hd6
  have hLHS : (a3 * r) ^ 2 * d ^ 6 =
      4 * d ^ 2 * (2 * e1 * e2 * b01 * b12 - d * (b22 * b01 ^ 2 + b00 * b12 ^ 2)) := by
    calc (a3 * r) ^ 2 * d ^ 6 = (a3 * d) ^ 2 * (r * d) ^ 2 * d ^ 2 := by ring1
      _ = 2 ^ 2 * (-(e2 * b01 + e1 * b12)) ^ 2 * d ^ 2 := by rw [h3, hR]
      _ = 4 * d ^ 2 * (e2 ^ 2 * b01 ^ 2 + 2 * e1 * e2 * b01 * b12 + e1 ^ 2 * b12 ^ 2) := by ring1
      _ = 4 * d ^ 2 * (-(d * b22) * b01 ^ 2 + 2 * e1 * e2 * b01 * b12 + -(d * b00) * b12 ^ 2) := by
            rw [he1, he2]
      _ = _ := by ring1
  have hRHS : ((a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2) * d ^ 6 =
      4 * d ^ 2 * (2 * e1 * e2 * b01 * b12 - d * (b22 * b01 ^ 2 + b00 * b12 ^ 2)) := by
    calc ((a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2) * d ^ 6
        = (a3 * d) ^ 3 * (lam * d) ^ 3 + (a2 * d) * (a3 * d) ^ 2 * (lam * d) ^ 2 * d +
          (a1 * d) * (a3 * d) ^ 2 * (lam * d) * d ^ 2 + (a3 * d) ^ 2 * d ^ 4 := by ring1
      _ = 2 ^ 3 * (d ^ 2 * (e1 * e2 * (b00 * b22 + 3 * b02 ^ 2) -
            d * b02 * (3 * b00 * b22 + b02 ^ 2))) +
          (4 * b02 - b11) * 2 ^ 2 * (d ^ 2 * (b00 * b22 + b02 ^ 2) -
            2 * b02 * d * (e1 * e2)) * d +
          2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) * 2 ^ 2 *
            (e1 * e2 - b02 * d) * d ^ 2 + 2 ^ 2 * d ^ 4 := by
            rw [h3, h2, h1, hD1, hD2, hL3, hL2, hLam]
      _ = 4 * d ^ 2 * (2 * e1 * e2 * b01 * b12 - d * (b22 * b01 ^ 2 + b00 * b12 ^ 2)) +
          4 * d ^ 3 * (d - (b00 * (b11 * b22 - b12 ^ 2) - b01 * (b01 * b22 - b02 * b12) +
            b02 * (b01 * b12 - b02 * b11))) := by ring1
      _ = 4 * d ^ 2 * (2 * e1 * e2 * b01 * b12 - d * (b22 * b01 ^ 2 + b00 * b12 ^ 2)) +
          4 * d ^ 3 * (d - d) := by rw [← hDetExp]
      _ = _ := by ring1
  rw [hLHS, hRHS]

/-- In the canonical frame `A = stdJPos`, `P₁ = [1,0,0]` (`e₁ ≠ 0`), the tangent point
`Q_tan = (a₃ λ_tan, a₃ r_tan)` lies on `pencilCurve (stdJPos) B`. -/
theorem canon_tan_onCurve (hTwo : (2 : K) ≠ 0) (b00 b01 b02 b11 b12 b22 e1 : K)
    (hDet : (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ≠ 0)
    (he1 : e1 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b00))
    (he1Ne : e1 ≠ 0) :
    let B : Sym3 K := ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩
    let d := B.det
    let a1 := pencilDelta1 (stdJPos K) B / d
    let a2 := pencilDelta2 (stdJPos K) B / d
    let a3 := pencilDelta3 (stdJPos K) B / d
    let lam := (b00 * b11 - b01 ^ 2) / (2 * b00)
    let r := (b01 * (b02 + lam) - b00 * b12) / e1
    (a3 * r) ^ 2 = (a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2 := by
  intro B d a1 a2 a3 lam r
  have hb00 : b00 ≠ 0 := by
    intro h0; rw [h0, mul_zero, neg_zero] at he1
    exact ExplicitField.square_nonzero_of_nonzero he1Ne he1
  have h2b00 : 2 * b00 ≠ 0 := ExplicitField.mul_ne_zero hTwo hb00
  have hDen : b00 ^ 3 * d ^ 3 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hb00 3)
      (ExplicitField.pow_ne_zero_of_ne_zero hDet 3)
  have h1 : a1 * d = 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) := by
    dsimp only [a1]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta1 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h2 : a2 * d = 4 * b02 - b11 := by
    dsimp only [a2]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta2 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h3 : a3 * d = 2 := by
    dsimp only [a3]; rw [ExplicitField.div_mul_cancel _ hDet]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  have hu : 2 * b00 * lam = b00 * b11 - b01 ^ 2 := by
    dsimp only [lam]; rw [mul_comm (2 * b00), ExplicitField.div_mul_cancel _ h2b00]
  have hv : 2 * b00 * e1 * r = 2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2) := by
    dsimp only [r]
    calc 2 * b00 * e1 * ((b01 * (b02 + lam) - b00 * b12) / e1)
        = 2 * b00 * ((b01 * (b02 + lam) - b00 * b12) / e1 * e1) := by ring1
      _ = 2 * b00 * (b01 * (b02 + lam) - b00 * b12) := by rw [ExplicitField.div_mul_cancel _ he1Ne]
      _ = 2 * b00 * (b01 * b02 - b00 * b12) + b01 * (2 * b00 * lam) := by ring1
      _ = _ := by rw [hu]
  have ha3lam : a3 * lam * (b00 * d) = b00 * b11 - b01 ^ 2 := by
    calc a3 * lam * (b00 * d) = (a3 * d) * (b00 * lam) := by ring1
      _ = 2 * (b00 * lam) := by rw [h3]
      _ = 2 * b00 * lam := by ring1
      _ = b00 * b11 - b01 ^ 2 := hu
  have hDetExp : d = b00 * (b11 * b22 - b12 ^ 2) - b01 * (b01 * b22 - b02 * b12) +
      b02 * (b01 * b12 - b02 * b11) := by
    dsimp only [d, B]; unfold Sym3.det; ring1
  apply ExplicitField.eq_of_mul_eq_mul_right hDen
  have hLHS : (a3 * r) ^ 2 * (b00 ^ 3 * d ^ 3) =
      -((2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by ring1
      rw [this]; exact ExplicitField.mul_ne_zero hTwo hTwo
    apply ExplicitField.eq_of_mul_eq_mul_left h4
    calc 4 * ((a3 * r) ^ 2 * (b00 ^ 3 * d ^ 3))
        = -((a3 * d) ^ 2 * (2 * b00 * r) ^ 2 * (-(d * b00))) := by ring1
      _ = -((a3 * d) ^ 2 * (2 * b00 * r) ^ 2 * e1 ^ 2) := by rw [← he1]
      _ = -((a3 * d) ^ 2 * (2 * b00 * e1 * r) ^ 2) := by ring1
      _ = -(2 ^ 2 * (2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) := by
            rw [h3, hv]
      _ = 4 * -((2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) := by ring1
  have hRHS : ((a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2) *
        (b00 ^ 3 * d ^ 3) =
      -((2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) := by
    calc ((a3 * lam) ^ 3 + a2 * (a3 * lam) ^ 2 + a1 * a3 * (a3 * lam) + a3 ^ 2) * (b00 ^ 3 * d ^ 3)
        = (a3 * lam * (b00 * d)) ^ 3 + (a2 * d) * b00 * (a3 * lam * (b00 * d)) ^ 2 +
          (a1 * d) * (a3 * d) * b00 ^ 2 * (a3 * lam * (b00 * d)) + (a3 * d) ^ 2 * b00 ^ 3 * d := by
            ring1
      _ = (b00 * b11 - b01 ^ 2) ^ 3 + (4 * b02 - b11) * b00 * (b00 * b11 - b01 ^ 2) ^ 2 +
          2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) * 2 * b00 ^ 2 *
            (b00 * b11 - b01 ^ 2) + 2 ^ 2 * b00 ^ 3 * d := by
            rw [ha3lam, h2, h1, h3]
      _ = -((2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) +
          4 * b00 ^ 3 * (d - (b00 * (b11 * b22 - b12 ^ 2) - b01 * (b01 * b22 - b02 * b12) +
            b02 * (b01 * b12 - b02 * b11))) := by ring1
      _ = -((2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) ^ 2) +
          4 * b00 ^ 3 * (d - d) := by rw [← hDetExp]
      _ = _ := by ring1
  rw [hLHS, hRHS]

/-- If `b00 = 0` and `b01 = 0` in the canonical frame `A = stdJPos`, then the pencil cubic
has a double root and its discriminant vanishes. -/
theorem canon_disc_zero_of_b00_b01_zero (b02 b11 b12 b22 : K)
    (hDet : (⟨⟨0, b11, b22⟩, ⟨0, b02, b12⟩⟩ : Sym3 K).det ≠ 0) :
    let B : Sym3 K := ⟨⟨0, b11, b22⟩, ⟨0, b02, b12⟩⟩
    let d := B.det
    let a1 := pencilDelta1 (stdJPos K) B / d
    let a2 := pencilDelta2 (stdJPos K) B / d
    let a3 := pencilDelta3 (stdJPos K) B / d
    cubicDisc a2 (a1 * a3) (a3 ^ 2) = 0 := by
  intro B d a1 a2 a3
  have hd6 : d ^ 6 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hDet 6
  have h1 : a1 * d = 2 * (b02 ^ 2 - b02 * b11) := by
    dsimp only [a1]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta1 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h2 : a2 * d = 4 * b02 - b11 := by
    dsimp only [a2]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta2 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h3 : a3 * d = 2 := by
    dsimp only [a3]; rw [ExplicitField.div_mul_cancel _ hDet]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  have hdExp : d = -(b02 ^ 2 * b11) := by dsimp only [d, B]; unfold Sym3.det; ring1
  apply ExplicitField.eq_zero_of_mul_eq_zero_right hd6
  unfold cubicDisc
  calc (-4 * a2 ^ 3 * a3 ^ 2 + a2 ^ 2 * (a1 * a3) ^ 2 + 18 * a2 * (a1 * a3) * a3 ^ 2 -
          4 * (a1 * a3) ^ 3 - 27 * (a3 ^ 2) ^ 2) * d ^ 6
      = (a2 * d) ^ 2 * (a1 * d) ^ 2 * (a3 * d) ^ 2 -
        4 * (a1 * d) ^ 3 * (a3 * d) ^ 3 -
        4 * (a2 * d) ^ 3 * (a3 * d) ^ 2 * d -
        27 * (a3 * d) ^ 4 * d ^ 2 +
        18 * (a2 * d) * (a1 * d) * (a3 * d) ^ 3 * d := by ring1
    _ = (4 * b02 - b11) ^ 2 * (2 * (b02 ^ 2 - b02 * b11)) ^ 2 * 2 ^ 2 -
        4 * (2 * (b02 ^ 2 - b02 * b11)) ^ 3 * 2 ^ 3 -
        4 * (4 * b02 - b11) ^ 3 * 2 ^ 2 * (-(b02 ^ 2 * b11)) -
        27 * 2 ^ 4 * (-(b02 ^ 2 * b11)) ^ 2 +
        18 * (4 * b02 - b11) * (2 * (b02 ^ 2 - b02 * b11)) * 2 ^ 3 * (-(b02 ^ 2 * b11)) := by
          rw [h1, h2, h3, hdExp]
    _ = 0 := by ring1

/-- Canonical 2-point tangent cocycle: on any smooth Weierstrass curve with `(b2, b4, b6)` equal to
`(a₂, a₁ a₃, a₃²)` of `(stdJPos, B)`, the tangent point `Q_tan(P₁, e₁)` plus the chord point
`Q(P₁, -e₁; P₂, e₂)` equals `Q(P₁, e₁; P₂, e₂)`. -/
theorem canon_cocycle_tan [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (b00 b01 b02 b11 b12 b22 e1 e2 : K)
    (hDet : (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ≠ 0)
    (he1 : e1 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b00))
    (he2 : e2 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b22))
    (he1Ne : e1 ≠ 0)
    (E : WeierstrassCurve K)
    (hEb2 : E.b2 = pencilDelta2 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det)
    (hEb4 : E.b4 = pencilDelta1 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
      (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det))
    (_hEb6 : E.b6 = (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det) ^ 2)
    (hOn1 : (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        ((b01 * (b02 + (b00 * b11 - b01 ^ 2) / (2 * b00)) - b00 * b12) / e1)) ^ 2 =
      E.evalCubic (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        ((b00 * b11 - b01 ^ 2) / (2 * b00))))
    (hOn2 : (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        (-(e2 * b01 + (-e1) * b12) / (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det)) ^ 2 =
      E.evalCubic (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        ((-e1) * e2 / (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det - b02)))
    (hOn3 : (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        (-(e2 * b01 + e1 * b12) / (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det)) ^ 2 =
      E.evalCubic (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
        (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
        (e1 * e2 / (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det - b02))) :
    Point.add (Point.affine _ _ hOn1) (Point.affine _ _ hOn2) = Point.affine _ _ hOn3 := by
  set B : Sym3 K := ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩
  set d := B.det
  set a1 := pencilDelta1 (stdJPos K) B / d
  set a2 := pencilDelta2 (stdJPos K) B / d
  set a3 := pencilDelta3 (stdJPos K) B / d
  set lam1 := (b00 * b11 - b01 ^ 2) / (2 * b00)
  set x1 := a3 * lam1
  set y1 := a3 * ((b01 * (b02 + lam1) - b00 * b12) / e1)
  set x2 := a3 * ((-e1) * e2 / d - b02)
  set y2 := a3 * (-(e2 * b01 + (-e1) * b12) / d)
  set x3 := a3 * (e1 * e2 / d - b02)
  set y3 := a3 * (-(e2 * b01 + e1 * b12) / d)
  have hb00 : b00 ≠ 0 := by
    intro h0; rw [h0, mul_zero, neg_zero] at he1
    exact ExplicitField.square_nonzero_of_nonzero he1Ne he1
  have h2b00 : 2 * b00 ≠ 0 := ExplicitField.mul_ne_zero hTwo hb00
  have h1 : a1 * d = 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) := by
    dsimp only [a1]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta1 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h2 : a2 * d = 4 * b02 - b11 := by
    dsimp only [a2]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta2 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h3 : a3 * d = 2 := by
    dsimp only [a3]; rw [ExplicitField.div_mul_cancel _ hDet]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  have hu : 2 * b00 * lam1 = b00 * b11 - b01 ^ 2 := by
    dsimp only [lam1]; rw [mul_comm (2 * b00), ExplicitField.div_mul_cancel _ h2b00]
  have hx1 : x1 * (b00 * d) = b00 * b11 - b01 ^ 2 := by
    dsimp only [x1]; calc a3 * lam1 * (b00 * d) = (a3 * d) * (b00 * lam1) := by ring1
      _ = 2 * (b00 * lam1) := by rw [h3]
      _ = 2 * b00 * lam1 := by ring1
      _ = _ := hu
  have hy1 : y1 * (e1 * b00 * d) =
      2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2) := by
    dsimp only [y1]
    calc a3 * ((b01 * (b02 + lam1) - b00 * b12) / e1) * (e1 * b00 * d)
        = (a3 * d) * b00 * ((b01 * (b02 + lam1) - b00 * b12) / e1 * e1) := by ring1
      _ = 2 * b00 * (b01 * (b02 + lam1) - b00 * b12) := by
            rw [h3, ExplicitField.div_mul_cancel _ he1Ne]
      _ = 2 * b00 * (b01 * b02 - b00 * b12) + b01 * (2 * b00 * lam1) := by ring1
      _ = _ := by rw [hu]
  have hx2 : x2 * d ^ 2 = -2 * e1 * e2 - 2 * b02 * d := by
    dsimp only [x2]
    calc a3 * ((-e1) * e2 / d - b02) * d ^ 2 = (a3 * d) * ((-e1) * e2 / d * d - b02 * d) := by ring1
      _ = 2 * ((-e1) * e2 - b02 * d) := by rw [h3, ExplicitField.div_mul_cancel _ hDet]
      _ = _ := by ring1
  have hy2 : y2 * d ^ 2 = -2 * e2 * b01 + 2 * e1 * b12 := by
    dsimp only [y2]
    calc a3 * (-(e2 * b01 + (-e1) * b12) / d) * d ^ 2
        = (a3 * d) * (-(e2 * b01 + (-e1) * b12) / d * d) := by ring1
      _ = 2 * -(e2 * b01 + (-e1) * b12) := by rw [h3, ExplicitField.div_mul_cancel _ hDet]
      _ = _ := by ring1
  have hx3 : x3 * d ^ 2 = 2 * e1 * e2 - 2 * b02 * d := by
    dsimp only [x3]
    calc a3 * (e1 * e2 / d - b02) * d ^ 2 = (a3 * d) * (e1 * e2 / d * d - b02 * d) := by ring1
      _ = 2 * (e1 * e2 - b02 * d) := by rw [h3, ExplicitField.div_mul_cancel _ hDet]
      _ = _ := by ring1
  have hy3 : y3 * d ^ 2 = -2 * e2 * b01 - 2 * e1 * b12 := by
    dsimp only [y3]
    calc a3 * (-(e2 * b01 + e1 * b12) / d) * d ^ 2
        = (a3 * d) * (-(e2 * b01 + e1 * b12) / d * d) := by ring1
      _ = 2 * -(e2 * b01 + e1 * b12) := by rw [h3, ExplicitField.div_mul_cancel _ hDet]
      _ = _ := by ring1
  set m := b01 / e1
  set c := y1 - m * x1
  have hm : m * e1 = b01 := ExplicitField.div_mul_cancel _ he1Ne
  have hm2 : m ^ 2 * (b00 * d) = -b01 ^ 2 := by
    have hE2 : e1 ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero he1Ne
    calc m ^ 2 * (b00 * d) = -(m ^ 2 * (-(d * b00))) := by ring1
      _ = -(m ^ 2 * e1 ^ 2) := by rw [← he1]
      _ = -((m * e1) ^ 2) := by ring1
      _ = -b01 ^ 2 := by rw [hm]
  have hCol : Point.add (Point.affine x1 y1 hOn1) (Point.affine x2 y2 hOn2) =
      (Point.affine x3 (-y3) (by rw [← hOn3]; ring1)).neg := by
    apply Point.add_eq_neg_of_line_factor (lam := m) (nu := c) hTwo
    · dsimp only [c]; ring1
    · have hDen : e1 * b00 * d ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero he1Ne hb00)
          (ExplicitField.square_nonzero_of_nonzero hDet)
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      dsimp only [c]
      calc y2 * (e1 * b00 * d ^ 2)
          = (y2 * d ^ 2) * e1 * b00 := by ring1
        _ = (-2 * e2 * b01 + 2 * e1 * b12) * e1 * b00 := by rw [hy2]
        _ = -2 * e1 * e2 * b00 * b01 + 2 * e1 ^ 2 * b00 * b12 := by ring1
        _ = -2 * e1 * e2 * b00 * b01 + 2 * -(d * b00) * b00 * b12 := by rw [he1]
        _ = b01 * ((-2 * e1 * e2 - 2 * b02 * d) * b00 - (b00 * b11 - b01 ^ 2) * d) +
            (2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) * d := by ring1
        _ = (m * e1) * ((x2 * d ^ 2) * b00 - (x1 * (b00 * d)) * d) +
            (y1 * (e1 * b00 * d)) * d := by rw [hm, hx2, hx1, hy1]
        _ = (m * x2 + (y1 - m * x1)) * (e1 * b00 * d ^ 2) := by ring1
    · have hDen : e1 * b00 * d ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero he1Ne hb00)
          (ExplicitField.square_nonzero_of_nonzero hDet)
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      dsimp only [c]
      calc (-y3) * (e1 * b00 * d ^ 2)
          = -(y3 * d ^ 2) * e1 * b00 := by ring1
        _ = -(-2 * e2 * b01 - 2 * e1 * b12) * e1 * b00 := by rw [hy3]
        _ = 2 * e1 * e2 * b00 * b01 + 2 * e1 ^ 2 * b00 * b12 := by ring1
        _ = 2 * e1 * e2 * b00 * b01 + 2 * -(d * b00) * b00 * b12 := by rw [he1]
        _ = b01 * ((2 * e1 * e2 - 2 * b02 * d) * b00 - (b00 * b11 - b01 ^ 2) * d) +
            (2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) * d := by ring1
        _ = (m * e1) * ((x3 * d ^ 2) * b00 - (x1 * (b00 * d)) * d) +
            (y1 * (e1 * b00 * d)) * d := by rw [hm, hx3, hx1, hy1]
        _ = (m * x3 + (y1 - m * x1)) * (e1 * b00 * d ^ 2) := by ring1
    · have hDen : b00 * d ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero hb00 (ExplicitField.square_nonzero_of_nonzero hDet)
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      rw [hEb2]
      calc (x1 + x2 + x3) * (b00 * d ^ 2)
          = (x1 * (b00 * d)) * d + b00 * (x2 * d ^ 2 + x3 * d ^ 2) := by ring1
        _ = (b00 * b11 - b01 ^ 2) * d +
            b00 * ((-2 * e1 * e2 - 2 * b02 * d) + (2 * e1 * e2 - 2 * b02 * d)) := by
              rw [hx1, hx2, hx3]
        _ = (-b01 ^ 2 - (4 * b02 - b11) * b00) * d := by ring1
        _ = (m ^ 2 * (b00 * d) - (a2 * d) * b00) * d := by rw [hm2, h2]
        _ = (m ^ 2 - a2) * (b00 * d ^ 2) := by ring1
    · have hDen : b00 * d ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero hb00 (ExplicitField.square_nonzero_of_nonzero hDet)
      have hmc : m * c * (b00 * d ^ 2) = -2 * b01 * (b01 * b02 - b00 * b12) := by
        apply ExplicitField.eq_of_mul_eq_mul_left hb00
        dsimp only [c]
        calc b00 * (m * (y1 - m * x1) * (b00 * d ^ 2))
            = -(m * y1 * b00 * d * (-(d * b00))) - (m ^ 2 * (b00 * d)) * (x1 * (b00 * d)) := by ring1
          _ = -(m * y1 * b00 * d * e1 ^ 2) - (m ^ 2 * (b00 * d)) * (x1 * (b00 * d)) := by rw [← he1]
          _ = -(m * e1) * (y1 * (e1 * b00 * d)) - (m ^ 2 * (b00 * d)) * (x1 * (b00 * d)) := by ring1
          _ = -b01 * (2 * b00 * (b01 * b02 - b00 * b12) + b01 * (b00 * b11 - b01 ^ 2)) -
              (-b01 ^ 2) * (b00 * b11 - b01 ^ 2) := by rw [hm, hy1, hm2, hx1]
          _ = b00 * (-2 * b01 * (b01 * b02 - b00 * b12)) := by ring1
      have hx2x3 : (x2 * x3) * d ^ 2 = 4 * (b02 ^ 2 - b00 * b22) := by
        have hd2 : d ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hDet
        apply ExplicitField.eq_of_mul_eq_mul_right hd2
        calc (x2 * x3) * d ^ 2 * d ^ 2 = (x2 * d ^ 2) * (x3 * d ^ 2) := by ring1
          _ = (-2 * e1 * e2 - 2 * b02 * d) * (2 * e1 * e2 - 2 * b02 * d) := by rw [hx2, hx3]
          _ = 4 * b02 ^ 2 * d ^ 2 - 4 * e1 ^ 2 * e2 ^ 2 := by ring1
          _ = 4 * b02 ^ 2 * d ^ 2 - 4 * -(d * b00) * -(d * b22) := by rw [he1, he2]
          _ = 4 * (b02 ^ 2 - b00 * b22) * d ^ 2 := by ring1
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      rw [hEb4]
      have hx23Sum : (x2 + x3) * d = -4 * b02 := by
        apply ExplicitField.eq_of_mul_eq_mul_right hDet
        calc (x2 + x3) * d * d = x2 * d ^ 2 + x3 * d ^ 2 := by ring1
          _ = (-2 * e1 * e2 - 2 * b02 * d) + (2 * e1 * e2 - 2 * b02 * d) := by rw [hx2, hx3]
          _ = -4 * b02 * d := by ring1
      calc (x1 * x2 + x2 * x3 + x3 * x1) * (b00 * d ^ 2)
          = (x1 * (b00 * d)) * ((x2 + x3) * d) + b00 * ((x2 * x3) * d ^ 2) := by ring1
        _ = (b00 * b11 - b01 ^ 2) * (-4 * b02) + b00 * (4 * (b02 ^ 2 - b00 * b22)) := by
              rw [hx1, hx23Sum, hx2x3]
        _ = 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) * 2 * b00 -
            2 * (-2 * b01 * (b01 * b02 - b00 * b12)) := by ring1
        _ = (a1 * d) * (a3 * d) * b00 - 2 * (m * c * (b00 * d ^ 2)) := by rw [h1, h3, hmc]
        _ = (a1 * a3 - 2 * m * c) * (b00 * d ^ 2) := by ring1
  rw [hCol]; exact Point.affine_ext rfl (by ring1)

/-- Canonical 3-point distinct cocycle: for `P₁ = [1,0,0]`, `P₂ = [0,0,1]`, `P₃ = [1,1,1]` on
`stdJPos`, `Q₁₂ + Q₂₃ = Q₁₃` on any smooth Weierstrass curve matching `pencilCurve (stdJPos) B`. -/
theorem canon_cocycle_distinct [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (b00 b01 b02 b11 b12 b22 e1 e2 e3 : K)
    (hDet : (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ≠ 0)
    (he1 : e1 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b00))
    (he2 : e2 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det * b22))
    (he3 : e3 ^ 2 = -((⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
      (b00 + b11 + b22 + 2 * (b01 + b02 + b12))))
    (E : WeierstrassCurve K)
    (hEb2 : E.b2 = pencilDelta2 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det)
    (hEb4 : E.b4 = pencilDelta1 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det *
      (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det))
    (_hEb6 : E.b6 = (pencilDelta3 (stdJPos K) ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ /
      (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det) ^ 2)
    (x12 y12 x23 y23 x13 y13 : K)
    (hOn12 : y12 ^ 2 = E.evalCubic x12)
    (hOn23 : y23 ^ 2 = E.evalCubic x23)
    (hOn13 : y13 ^ 2 = E.evalCubic x13)
    (hx12 : x12 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      2 * (e1 * e2 - b02 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det))
    (hy12 : y12 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      -2 * (e2 * b01 + e1 * b12))
    (hx23 : x23 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      2 * (e2 * e3 - (b02 + b12 + b22) * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det))
    (hy23 : y23 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      2 * (e2 * (b01 + 2 * b02 + b11 + 3 * b12 + 2 * b22) + e3 * (b12 + 2 * b22)))
    (hx13 : x13 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      2 * (e1 * e3 - (b00 + b01 + b02) * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det))
    (hy13 : y13 * (⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩ : Sym3 K).det ^ 2 =
      -2 * (e1 * (2 * b00 + 3 * b01 + 2 * b02 + b11 + b12) + e3 * (2 * b00 + b01))) :
    Point.add (Point.affine x12 y12 hOn12) (Point.affine x23 y23 hOn23) =
      Point.affine x13 y13 hOn13 := by
  set B : Sym3 K := ⟨⟨b00, b11, b22⟩, ⟨b01, b02, b12⟩⟩
  set d := B.det
  set a1 := pencilDelta1 (stdJPos K) B / d
  set a2 := pencilDelta2 (stdJPos K) B / d
  set a3 := pencilDelta3 (stdJPos K) B / d
  have hd2 : d ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hDet
  have hd3 : d ^ 3 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hDet 3
  have hd4 : d ^ 4 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hDet 4
  have h1 : a1 * d = 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) := by
    dsimp only [a1]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta1 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h2 : a2 * d = 4 * b02 - b11 := by
    dsimp only [a2]; rw [ExplicitField.div_mul_cancel _ hDet]
    unfold pencilDelta2 stdJPos symTrace Sym3.adj; dsimp only [B]; ring1
  have h3 : a3 * d = 2 := by
    dsimp only [a3]; rw [ExplicitField.div_mul_cancel _ hDet]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  set m := -(e1 + e2 + e3) / d
  set c := y12 - m * x12
  have hm : m * d = -(e1 + e2 + e3) := ExplicitField.div_mul_cancel _ hDet
  have hc : c * d ^ 3 = -2 * d * (e2 * b01 + e1 * b12) + 2 * (e1 + e2 + e3) * (e1 * e2 - b02 * d) := by
    dsimp only [c]
    calc (y12 - m * x12) * d ^ 3 = (y12 * d ^ 2) * d - (m * d) * (x12 * d ^ 2) := by ring1
      _ = (-2 * (e2 * b01 + e1 * b12)) * d - (-(e1 + e2 + e3)) * (2 * (e1 * e2 - b02 * d)) := by
            rw [hy12, hm, hx12]
      _ = _ := by ring1
  have hCol : Point.add (Point.affine x12 y12 hOn12) (Point.affine x23 y23 hOn23) =
      (Point.affine x13 (-y13) (by rw [← hOn13]; ring1)).neg := by
    apply Point.add_eq_neg_of_line_factor (lam := m) (nu := c) hTwo
    · dsimp only [c]; ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hd3
      dsimp only [c]
      have hR : (m * x23 + (y12 - m * x12)) * d ^ 3 =
          (m * d) * (x23 * d ^ 2 - x12 * d ^ 2) + (y12 * d ^ 2) * d := by ring1
      rw [hR, hm, hx23, hx12, hy12]
      have hExp : -(e1 + e2 + e3) * (2 * (e2 * e3 - (b02 + b12 + b22) * d) - 2 * (e1 * e2 - b02 * d)) +
            -2 * (e2 * b01 + e1 * b12) * d =
          -2 * e2 * e3 ^ 2 + 2 * e2 * e1 ^ 2 + 2 * (e1 - e3) * e2 ^ 2 +
            2 * d * (e1 * (b12 + b22 - b12) + e2 * (b12 + b22 - b01) + e3 * (b12 + b22)) := by ring1
      rw [hExp, he1, he2, he3]
      calc y23 * d ^ 3 = (y23 * d ^ 2) * d := by ring1
        _ = 2 * (e2 * (b01 + 2 * b02 + b11 + 3 * b12 + 2 * b22) + e3 * (b12 + 2 * b22)) * d := by
              rw [hy23]
        _ = _ := by ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hd3
      dsimp only [c]
      have hR : (m * x13 + (y12 - m * x12)) * d ^ 3 =
          (m * d) * (x13 * d ^ 2 - x12 * d ^ 2) + (y12 * d ^ 2) * d := by ring1
      rw [hR, hm, hx13, hx12, hy12]
      have hExp : -(e1 + e2 + e3) * (2 * (e1 * e3 - (b00 + b01 + b02) * d) - 2 * (e1 * e2 - b02 * d)) +
            -2 * (e2 * b01 + e1 * b12) * d =
          -2 * e1 * e3 ^ 2 + 2 * e1 * e2 ^ 2 + 2 * (e2 - e3) * e1 ^ 2 +
            2 * d * (e1 * (b00 + b01 - b12) + e2 * (b00 + b01 - b01) + e3 * (b00 + b01)) := by ring1
      rw [hExp, he1, he2, he3]
      calc (-y13) * d ^ 3 = -(y13 * d ^ 2) * d := by ring1
        _ = -(-2 * (e1 * (2 * b00 + 3 * b01 + 2 * b02 + b11 + b12) + e3 * (2 * b00 + b01))) * d := by
              rw [hy13]
        _ = _ := by ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hd2
      rw [hEb2]
      calc (x12 + x23 + x13) * d ^ 2 = x12 * d ^ 2 + x23 * d ^ 2 + x13 * d ^ 2 := by ring1
        _ = 2 * (e1 * e2 - b02 * d) + 2 * (e2 * e3 - (b02 + b12 + b22) * d) +
            2 * (e1 * e3 - (b00 + b01 + b02) * d) := by rw [hx12, hx23, hx13]
        _ = (-(e1 + e2 + e3)) ^ 2 - (4 * b02 - b11) * d -
            (e1 ^ 2 + d * b00) - (e2 ^ 2 + d * b22) -
            (e3 ^ 2 + d * (b00 + b11 + b22 + 2 * (b01 + b02 + b12))) := by ring1
        _ = (m * d) ^ 2 - (a2 * d) * d := by rw [hm, h2, he1, he2, he3]; ring1
        _ = (m ^ 2 - a2) * d ^ 2 := by ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hd4
      rw [hEb4]
      have hLHS : (x12 * x23 + x23 * x13 + x13 * x12) * d ^ 4 =
          (x12 * d ^ 2) * (x23 * d ^ 2) + (x23 * d ^ 2) * (x13 * d ^ 2) +
            (x13 * d ^ 2) * (x12 * d ^ 2) := by ring1
      have hRHS : (a1 * a3 - 2 * m * c) * d ^ 4 =
          (a1 * d) * (a3 * d) * d ^ 2 - 2 * (m * d) * (c * d ^ 3) := by ring1
      rw [hLHS, hRHS, hx12, hx23, hx13, h1, h3, hm, hc]
      have hLSimp : 2 * (e1 * e2 - b02 * d) * (2 * (e2 * e3 - (b02 + b12 + b22) * d)) +
            2 * (e2 * e3 - (b02 + b12 + b22) * d) * (2 * (e1 * e3 - (b00 + b01 + b02) * d)) +
            2 * (e1 * e3 - (b00 + b01 + b02) * d) * (2 * (e1 * e2 - b02 * d)) =
          4 * (e1 * e3 * e2 ^ 2 + e1 * e2 * e3 ^ 2 + e2 * e3 * e1 ^ 2 -
            d * ((b00 + b01 + 2 * b02) * (e2 * e3) + (2 * b02 + b12 + b22) * (e1 * e3) +
              (b00 + b01 + 2 * b02 + b12 + b22) * (e1 * e2)) +
            d ^ 2 * (b02 * (b02 + b12 + b22) + (b02 + b12 + b22) * (b00 + b01 + b02) +
              (b00 + b01 + b02) * b02)) := by ring1
      have hRSimp : 2 * (b01 * b12 - b02 * b11 - (b00 * b22 - b02 ^ 2)) * 2 * d ^ 2 -
            2 * -(e1 + e2 + e3) *
              (-2 * d * (e2 * b01 + e1 * b12) + 2 * (e1 + e2 + e3) * (e1 * e2 - b02 * d)) =
          4 * ((b01 * b12 - b02 * b11 - b00 * b22 + b02 ^ 2) * d ^ 2 -
            d * (b12 * e1 ^ 2 + b01 * e2 ^ 2 + (b01 + b12) * (e1 * e2) +
              b01 * (e2 * e3) + b12 * (e1 * e3)) +
            (e1 * e2 * e1 ^ 2 + e1 * e2 * e2 ^ 2 + e1 * e2 * e3 ^ 2 +
              2 * e1 ^ 2 * e2 ^ 2 + 2 * e1 * e3 * e2 ^ 2 + 2 * e2 * e3 * e1 ^ 2) -
            b02 * d * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + 2 * (e1 * e2 + e2 * e3 + e1 * e3))) := by ring1
      rw [hLSimp, hRSimp, he1, he2, he3]
      ring1
  rw [hCol]; exact Point.affine_ext rfl (by ring1)

/-! ## Canonical 2-point and 3-point conic frames and congruence invariance -/

/-- Matrix-transpose cross-product identity: `Mᵀ ((M u) × (M v)) = M.det • (u × v)`. -/
theorem mat3_transpose_cross_mulVec (M : Mat3 K) (u v : Vec3 K) :
    M.transpose.mulVec (Vec3.cross (M.mulVec u) (M.mulVec v)) =
      Vec3.scale M.det (Vec3.cross u v) := by
  unfold Mat3.transpose Mat3.mulVec Vec3.cross Mat3.det Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Congruence-scaling invariance of `(pencilA1, pencilA2, pencilA3)`:
if `Mᵀ A M = β • stdJPos` (`M.det ≠ 0`, `β ≠ 0`) and `B' = β⁻¹ • (Mᵀ B M)`, then
`(stdJPos, B')` has the exact same `(a₁, a₂, a₃)` as `(C, D)`! -/
theorem canon_frame_pencilA_eq (C D : SmoothConic K) (M : Mat3 K) (β : K)
    (hM : M.det ≠ 0) (hβ : β ≠ 0)
    (hCong : Sym3.congruence M C.mat = Sym3.scale β (stdJPos K)) :
    let B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
    B'.det ≠ 0 ∧
      pencilDelta1 (stdJPos K) B' / B'.det = pencilA1 C D ∧
      pencilDelta2 (stdJPos K) B' / B'.det = pencilA2 C D ∧
      pencilDelta3 (stdJPos K) B' / B'.det = pencilA3 C D := by
  intro B'
  have hβInv : β⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hβ
  have hB'Det : B'.det = β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det := by
    have h0 := pencilDelta0_scale β⁻¹ β⁻¹ (Sym3.congruence M C.mat) (Sym3.congruence M D.mat)
    have hC := pencilDelta0_congruence M C.mat D.mat
    unfold pencilDelta0 at h0 hC
    dsimp only [B']; rw [h0, hC]; ring1
  have hFactorNe : β⁻¹ ^ 3 * M.det ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hβInv 3)
      (ExplicitField.square_nonzero_of_nonzero hM)
  have hDetNe : B'.det ≠ 0 := by
    rw [hB'Det]; exact ExplicitField.mul_ne_zero hFactorNe D.det_ne_zero
  have hStd : stdJPos K = Sym3.scale β⁻¹ (Sym3.congruence M C.mat) := by
    rw [hCong]
    have hMul : β⁻¹ * β = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hβ
    unfold Sym3.scale stdJPos
    exact Sym3.ext
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]; ring1)
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]; ring1)
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]; rw [mul_one, hMul])
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]
          calc (-2 : K) = 1 * -2 := by ring1
            _ = (β⁻¹ * β) * -2 := by rw [← hMul]
            _ = β⁻¹ * (β * -2) := by ring1)
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]; ring1)
      (by dsimp only [Sym3.a00, Sym3.a11, Sym3.a22, Sym3.a01, Sym3.a02, Sym3.a12]; ring1)
  have hD1 : pencilDelta1 (stdJPos K) B' = (β⁻¹ ^ 3 * M.det ^ 2) * pencilDelta1 C.mat D.mat := by
    dsimp only [B']; rw [hStd, pencilDelta1_scale, pencilDelta1_congruence]; ring1
  have hD2 : pencilDelta2 (stdJPos K) B' = (β⁻¹ ^ 3 * M.det ^ 2) * pencilDelta2 C.mat D.mat := by
    dsimp only [B']; rw [hStd, pencilDelta2_scale, pencilDelta2_congruence]; ring1
  have hD3 : pencilDelta3 (stdJPos K) B' = (β⁻¹ ^ 3 * M.det ^ 2) * pencilDelta3 C.mat D.mat := by
    dsimp only [B']; rw [hStd, pencilDelta3_scale, pencilDelta3_congruence]; ring1
  have hDivCancel : ∀ x : K,
      ((β⁻¹ ^ 3 * M.det ^ 2) * x) / ((β⁻¹ ^ 3 * M.det ^ 2) * D.mat.det) = x / D.mat.det := by
    intro x
    have hDen : (β⁻¹ ^ 3 * M.det ^ 2) * D.mat.det ≠ 0 :=
      ExplicitField.mul_ne_zero hFactorNe D.det_ne_zero
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    rw [ExplicitField.div_mul_cancel _ hDen]
    calc (β⁻¹ ^ 3 * M.det ^ 2) * x
        = (β⁻¹ ^ 3 * M.det ^ 2) * (x / D.mat.det * D.mat.det) := by
            rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
      _ = x / D.mat.det * ((β⁻¹ ^ 3 * M.det ^ 2) * D.mat.det) := by ring1
  exact ⟨hDetNe,
    by rw [hD1, hB'Det]; exact hDivCancel _,
    by rw [hD2, hB'Det]; exact hDivCancel _,
    by rw [hD3, hB'Det]; exact hDivCancel _⟩

/-- Construct a 2-point canonical frame `M₂` for any two distinct points `P₁, P₂ ∈ C` (`2 ≠ 0`):
`M₂ [1,0,0] = P₁`, `M₂ [0,0,1] = (A.det * α / 2) • P₂`, and
`M₂ᵀ A M₂ = (A.det * α² / 2) • stdJPos` with `M₂.det ≠ 0`. -/
theorem frame2_exists [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    {P₁ P₂ : P2Point K} (h₁ : C.contains P₁) (h₂ : C.contains P₂) (hNe : ¬ P₁.Eq P₂) :
    ∃ (M : Mat3 K) (β c₂ : K),
      M.det ≠ 0 ∧ β ≠ 0 ∧ c₂ ≠ 0 ∧
      Sym3.congruence M C.mat = Sym3.scale β (stdJPos K) ∧
      M.mulVec ⟨1, 0, 0⟩ = P₁.coords ∧
      M.mulVec ⟨0, 0, 1⟩ = Vec3.scale c₂ P₂.coords := by
  set α := C.mat.bform P₁.coords P₂.coords
  have hα : α ≠ 0 := bform_ne_zero_of_ne C h₁ h₂ hNe
  set Q := Vec3.cross (C.mat.mulVec P₁.coords) (C.mat.mulVec P₂.coords)
  set c₂ := C.mat.det * α / 2
  set β := C.mat.det * α ^ 2 / 2
  have hc₂ : c₂ ≠ 0 := ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero C.det_ne_zero hα) hTwo
  have hβ : β ≠ 0 :=
    ExplicitField.div_ne_zero
      (ExplicitField.mul_ne_zero C.det_ne_zero (ExplicitField.square_nonzero_of_nonzero hα)) hTwo
  set M := Mat3.ofCols P₁.coords Q (Vec3.scale c₂ P₂.coords)
  have hP1Q : C.mat.bform P₁.coords Q = 0 := by
    change Vec3.dot P₁.coords (C.mat.mulVec Q) = 0
    have hSym : Vec3.dot P₁.coords (C.mat.mulVec Q) = Vec3.dot Q (C.mat.mulVec P₁.coords) := by
      unfold Vec3.dot Sym3.mulVec; ring1
    rw [hSym]; dsimp only [Q]
    unfold Vec3.dot Vec3.cross; ring1
  have hP2Q : C.mat.bform P₂.coords Q = 0 := by
    have hSym : C.mat.bform P₂.coords Q = Vec3.dot Q (C.mat.mulVec P₂.coords) := by
      unfold Sym3.bform Vec3.dot Sym3.mulVec; ring1
    rw [hSym]; dsimp only [Q]
    unfold Vec3.dot Vec3.cross; ring1
  have hQQ : C.mat.qform Q = -2 * β := by
    have hQAdj : Q = C.mat.adj.mulVec (Vec3.cross P₁.coords P₂.coords) :=
      Sym3.cross_mulVec C.mat P₁.coords P₂.coords
    have hAQ : C.mat.mulVec Q = Vec3.scale C.mat.det (Vec3.cross P₁.coords P₂.coords) := by
      rw [hQAdj, Sym3.mulVec_adj_mulVec]
    have hQF : C.mat.qform Q = C.mat.det * C.mat.adj.qform (Vec3.cross P₁.coords P₂.coords) := by
      change Vec3.dot Q (C.mat.mulVec Q) = _
      rw [hAQ, dot_scale_right, hQAdj]
      unfold Sym3.qform Sym3.bform; rw [Vec3.dot_comm]
    rw [hQF, Sym3.qform_adj_cross, h₁, h₂]
    have h2β : 2 * β = C.mat.det * α ^ 2 := by
      dsimp only [β]; rw [mul_comm, ExplicitField.div_mul_cancel _ hTwo]
    calc C.mat.det * (0 * 0 - α ^ 2) = -(C.mat.det * α ^ 2) := by ring1
      _ = -(2 * β) := by rw [← h2β]
      _ = -2 * β := by ring1
  have hCong : Sym3.congruence M C.mat = Sym3.scale β (stdJPos K) := by
    have hC0 : M.mulVec ⟨1, 0, 0⟩ = P₁.coords := by
      dsimp only [M]; rw [Mat3.ofCols_mulVec]; unfold Vec3.add Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    have hC1 : M.mulVec ⟨0, 1, 0⟩ = Q := by
      dsimp only [M]; rw [Mat3.ofCols_mulVec]; unfold Vec3.add Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    have hC2 : M.mulVec ⟨0, 0, 1⟩ = Vec3.scale c₂ P₂.coords := by
      dsimp only [M]; rw [Mat3.ofCols_mulVec]; unfold Vec3.add Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    have hEntry : ∀ u v : Vec3 K, (Sym3.congruence M C.mat).bform u v =
        C.mat.bform (M.mulVec u) (M.mulVec v) := fun u v => Sym3.bform_congruence M C.mat u v
    have h00 : (Sym3.congruence M C.mat).a00 = 0 := by
      have : (Sym3.congruence M C.mat).a00 = (Sym3.congruence M C.mat).bform ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC0]; exact h₁
    have h01 : (Sym3.congruence M C.mat).a01 = 0 := by
      have : (Sym3.congruence M C.mat).a01 = (Sym3.congruence M C.mat).bform ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC0, hC1]; exact hP1Q
    have h02 : (Sym3.congruence M C.mat).a02 = β := by
      have : (Sym3.congruence M C.mat).a02 = (Sym3.congruence M C.mat).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC0, hC2]
      have hSc : C.mat.bform P₁.coords (Vec3.scale c₂ P₂.coords) = c₂ * α := by
        unfold α Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
      rw [hSc]
      apply ExplicitField.eq_of_mul_eq_mul_right hTwo
      dsimp only [c₂, β]
      calc C.mat.det * α / 2 * α * 2 = (C.mat.det * α / 2 * 2) * α := by ring1
        _ = C.mat.det * α * α := by rw [ExplicitField.div_mul_cancel _ hTwo]
        _ = C.mat.det * α ^ 2 := by ring1
        _ = C.mat.det * α ^ 2 / 2 * 2 := (ExplicitField.div_mul_cancel _ hTwo).symm
    have h11 : (Sym3.congruence M C.mat).a11 = -2 * β := by
      have : (Sym3.congruence M C.mat).a11 = (Sym3.congruence M C.mat).bform ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC1]; exact hQQ
    have h12 : (Sym3.congruence M C.mat).a12 = 0 := by
      have : (Sym3.congruence M C.mat).a12 = (Sym3.congruence M C.mat).bform ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC1, hC2]
      have hSc : C.mat.bform Q (Vec3.scale c₂ P₂.coords) = c₂ * C.mat.bform P₂.coords Q := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
      rw [hSc, hP2Q, mul_zero]
    have h22 : (Sym3.congruence M C.mat).a22 = 0 := by
      have : (Sym3.congruence M C.mat).a22 = (Sym3.congruence M C.mat).bform ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ := by
        unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [this, hEntry, hC2]
      have hSc : C.mat.bform (Vec3.scale c₂ P₂.coords) (Vec3.scale c₂ P₂.coords) =
          c₂ ^ 2 * C.mat.qform P₂.coords := by
        unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
      rw [hSc, h₂, mul_zero]
    unfold Sym3.scale stdJPos
    exact Sym3.ext (by rw [h00]; ring1) (by rw [h01]; ring1) (by rw [h02]; ring1)
      (by rw [h11]; ring1) (by rw [h12]; ring1) (by rw [h22]; ring1)
  have hMDet : M.det ≠ 0 := by
    intro h0
    have hD := Sym3.det_congruence M C.mat
    rw [hCong, h0] at hD
    have hStdDet : (Sym3.scale β (stdJPos K)).det = 2 * β ^ 3 := by
      unfold Sym3.scale stdJPos Sym3.det; ring1
    rw [hStdDet] at hD
    have hNZ : 2 * β ^ 3 ≠ 0 :=
      ExplicitField.mul_ne_zero hTwo (ExplicitField.pow_ne_zero_of_ne_zero hβ 3)
    exact hNZ (by rw [hD]; ring1)
  refine ⟨M, β, c₂, hMDet, hβ, hc₂, hCong, ?_, ?_⟩
  · dsimp only [M]; rw [Mat3.ofCols_mulVec]; unfold Vec3.add Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  · dsimp only [M]; rw [Mat3.ofCols_mulVec]; unfold Vec3.add Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Every point `P₁` on a smooth conic `C` (`2 ≠ 0`) admits a second distinct point `P₂ ∈ C`. -/
theorem exists_distinct_point_on_conic [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C : SmoothConic K) (P₁ : P2Point K) (h₁ : C.contains P₁) :
    ∃ P₂ : P2Point K, C.contains P₂ ∧ ¬ P₁.Eq P₂ := by
  let b := PonceletFlag.perpBasis P₁
  let L1 := b.1
  let L2 := b.2.1
  have hCross := PonceletFlag.perpBasis_cross P₁
  have hCrossNe : Vec3.cross L1 L2 ≠ Vec3.zero := by
    rw [hCross.1]; exact scale_ne_zero hCross.2 P₁.nonzero
  have hL1Ne : L1 ≠ Vec3.zero := by
    intro h0; apply hCrossNe; rw [h0]
    unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hL2Ne : L2 ≠ Vec3.zero := by
    intro h0; apply hCrossNe; rw [h0]
    unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  -- At least one of L1, L2 is not tangent to C (if both were tangent, both ∝ C.mat P₁, so L1 × L2 = 0)
  have hTanImp : ∀ L : Vec3 K, L ≠ Vec3.zero → Vec3.dot P₁.coords L = 0 → C.mat.adj.qform L = 0 →
      ∃ c : K, L = Vec3.scale c (C.mat.mulVec P₁.coords) := by
    intro L hL hInc hTan
    have hProp := cross_adj_mulVec_prop C.mat P₁.coords L P₁.nonzero hL hInc hTan
    have hSq0 : (vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec L)) L) ^ 2 = 0 := by
      rw [hProp.2, h₁]; ring1
    have hRat0 : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec L)) L = 0 := by
      by_cases hr : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec L)) L = 0
      · exact hr
      · exact False.elim (ExplicitField.square_nonzero_of_nonzero hr hSq0)
    have hCr0 : Vec3.cross P₁.coords (C.mat.adj.mulVec L) = Vec3.zero := by
      rw [hProp.1, hRat0, scale_zero]
    have hCr0' : Vec3.cross (C.mat.adj.mulVec L) P₁.coords = Vec3.zero := by
      have hAnti : Vec3.cross (C.mat.adj.mulVec L) P₁.coords =
          Vec3.scale (-1) (Vec3.cross P₁.coords (C.mat.adj.mulVec L)) := by
        unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hAnti, hCr0]; unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rcases exists_scale_of_cross_eq_zero P₁.nonzero hCr0' with ⟨c, hc⟩
    refine ⟨c / C.mat.det, ?_⟩
    have hMul := congrArg C.mat.mulVec hc
    rw [Sym3.mulVec_adj_mulVec, Sym3.mulVec_scale] at hMul
    calc L = Vec3.scale C.mat.det⁻¹ (Vec3.scale C.mat.det L) := by
          rw [Vec3.scale_scale, mul_comm, ExplicitField.mul_inv_cancel _ C.det_ne_zero, scale_one]
      _ = Vec3.scale C.mat.det⁻¹ (Vec3.scale c (C.mat.mulVec P₁.coords)) := by rw [hMul]
      _ = Vec3.scale (C.mat.det⁻¹ * c) (C.mat.mulVec P₁.coords) := Vec3.scale_scale _ _ _
      _ = Vec3.scale (c / C.mat.det) (C.mat.mulVec P₁.coords) := by
            congr 1; apply ExplicitField.eq_of_mul_eq_mul_right C.det_ne_zero
            calc C.mat.det⁻¹ * c * C.mat.det = c * (C.mat.det * C.mat.det⁻¹) := by ring1
              _ = c * 1 := by rw [ExplicitField.mul_inv_cancel _ C.det_ne_zero]
              _ = c := by ring1
              _ = c / C.mat.det * C.mat.det := (ExplicitField.div_mul_cancel _ C.det_ne_zero).symm
  have hNotBoth : ¬ (C.mat.adj.qform L1 = 0 ∧ C.mat.adj.qform L2 = 0) := by
    rintro ⟨ht1, ht2⟩
    rcases hTanImp L1 hL1Ne (PonceletFlag.perpBasis_dot1 P₁) ht1 with ⟨c1, hc1⟩
    rcases hTanImp L2 hL2Ne (PonceletFlag.perpBasis_dot2 P₁) ht2 with ⟨c2, hc2⟩
    apply hCrossNe
    rw [hc1, hc2, cross_scale_left, cross_scale_right, cross_self]
    unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  by_cases h1Tan : C.mat.adj.qform L1 = 0
  · have h2NotTan : C.mat.adj.qform L2 ≠ 0 := fun h2 => hNotBoth ⟨h1Tan, h2⟩
    let ℓ : P2Line K := ⟨L2, hL2Ne⟩
    have hInc : Incident P₁ ℓ := PonceletFlag.perpBasis_dot2 P₁
    refine ⟨otherPoint hTwo C P₁ ℓ h₁ hInc, otherPoint_contains hTwo C P₁ ℓ h₁ hInc, ?_⟩
    intro hEq
    exact h2NotTan ((otherPoint_fixed_iff hTwo C P₁ ℓ h₁ hInc).mp hEq.symm)
  · let ℓ : P2Line K := ⟨L1, hL1Ne⟩
    have hInc : Incident P₁ ℓ := PonceletFlag.perpBasis_dot1 P₁
    refine ⟨otherPoint hTwo C P₁ ℓ h₁ hInc, otherPoint_contains hTwo C P₁ ℓ h₁ hInc, ?_⟩
    intro hEq
    exact h1Tan ((otherPoint_fixed_iff hTwo C P₁ ℓ h₁ hInc).mp hEq.symm)

/-- Construct a 3-point canonical frame `M₃` for any three pairwise distinct points `P₁, P₂, P₃ ∈ C`
(`2 ≠ 0`): `M₃ [1,0,0] = c₁ • P₁`, `M₃ [0,0,1] = c₃ • P₂`, `M₃ [1,1,1] = P₃`, and
`M₃ᵀ A M₃ = β • stdJPos` with `M₃.det ≠ 0`. -/
theorem frame3_exists [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    {P₁ P₂ P₃ : P2Point K} (h₁ : C.contains P₁) (h₂ : C.contains P₂) (h₃ : C.contains P₃)
    (h12 : ¬ P₁.Eq P₂) (h23 : ¬ P₂.Eq P₃) (h13 : ¬ P₁.Eq P₃) :
    ∃ (M : Mat3 K) (β c₁ c₃ : K),
      M.det ≠ 0 ∧ β ≠ 0 ∧ c₁ ≠ 0 ∧ c₃ ≠ 0 ∧
      Sym3.congruence M C.mat = Sym3.scale β (stdJPos K) ∧
      M.mulVec ⟨1, 0, 0⟩ = Vec3.scale c₁ P₁.coords ∧
      M.mulVec ⟨0, 0, 1⟩ = Vec3.scale c₃ P₂.coords ∧
      M.mulVec ⟨1, 1, 1⟩ = P₃.coords := by
  rcases frame2_exists hTwo C h₁ h₂ h12 with ⟨M2, β2, k2, hM2Det, hβ2, hk2, hCong2, hM2_0, hM2_2⟩
  set v := Vec3.scale M2.det⁻¹ (M2.adj.mulVec P₃.coords)
  have hM2v : M2.mulVec v = P₃.coords := by
    dsimp only [v]
    rw [Mat3.mulVec_scale, ← Mat3.mulVec_mul, Mat3.mul_adj, Mat3.mulVec_scale_one,
      Vec3.scale_scale, mul_comm M2.det⁻¹ M2.det, ExplicitField.mul_inv_cancel _ hM2Det, scale_one]
  have hConicV : v.t * v.s = v.r ^ 2 := by
    have hQ := Sym3.qform_congruence M2 C.mat v
    rw [hM2v, h₃, hCong2] at hQ
    have hEval : (Sym3.scale β2 (stdJPos K)).qform v = 2 * β2 * (v.t * v.s - v.r ^ 2) := by
      unfold Sym3.scale stdJPos Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hEval] at hQ
    have hSub : v.t * v.s - v.r ^ 2 = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.mul_ne_zero hTwo hβ2) hQ
    calc v.t * v.s = (v.t * v.s - v.r ^ 2) + v.r ^ 2 := by ring1
      _ = 0 + v.r ^ 2 := by rw [hSub]
      _ = v.r ^ 2 := by ring1
  have hvt : v.t ≠ 0 := by
    intro ht0
    have hr0 : v.r = 0 := by
      have : v.r ^ 2 = 0 := by rw [← hConicV, ht0, zero_mul]
      by_cases h : v.r = 0; exact h; exact False.elim (ExplicitField.square_nonzero_of_nonzero h this)
    have hvEq : v = Vec3.scale v.s ⟨0, 0, 1⟩ := by
      unfold Vec3.scale; exact Vec3.ext (by rw [ht0]; ring1) (by rw [hr0]; ring1) (by ring1)
    have hP3Eq : P₃.coords = Vec3.scale (v.s * k2) P₂.coords := by
      have hM2s := congrArg M2.mulVec hvEq
      rw [hM2v, Mat3.mulVec_scale, hM2_2, Vec3.scale_scale] at hM2s
      exact hM2s
    have hvs : v.s ≠ 0 := by
      intro hs0; apply P₃.nonzero; rw [hP3Eq, hs0, zero_mul, scale_zero]
    exact h23 ⟨(v.s * k2)⁻¹, ExplicitField.inv_ne_zero (ExplicitField.mul_ne_zero hvs hk2),
      by rw [hP3Eq, Vec3.scale_scale, mul_comm _ (v.s * k2),
           ExplicitField.mul_inv_cancel _ (ExplicitField.mul_ne_zero hvs hk2), scale_one]⟩
  have hvs : v.s ≠ 0 := by
    intro hs0
    have hr0 : v.r = 0 := by
      have : v.r ^ 2 = 0 := by rw [← hConicV, hs0, mul_zero]
      by_cases h : v.r = 0; exact h; exact False.elim (ExplicitField.square_nonzero_of_nonzero h this)
    have hvEq : v = Vec3.scale v.t ⟨1, 0, 0⟩ := by
      unfold Vec3.scale; exact Vec3.ext (by ring1) (by rw [hr0]; ring1) (by rw [hs0]; ring1)
    have hP3Eq : P₃.coords = Vec3.scale v.t P₁.coords := by
      have hM2t := congrArg M2.mulVec hvEq
      rw [hM2v, Mat3.mulVec_scale, hM2_0] at hM2t
      exact hM2t
    exact h13 ⟨v.t⁻¹, ExplicitField.inv_ne_zero hvt,
      by rw [hP3Eq, Vec3.scale_scale, mul_comm _ v.t, ExplicitField.mul_inv_cancel _ hvt, scale_one]⟩
  have hvr : v.r ≠ 0 := by
    intro hr0
    have h0 : v.t * v.s = 0 := by rw [hConicV, hr0]; ring1
    exact ExplicitField.mul_ne_zero hvt hvs h0
  let Dmat : Mat3 K := ⟨⟨v.t, 0, 0⟩, ⟨0, v.r, 0⟩, ⟨0, 0, v.s⟩⟩
  let M3 := M2.mul Dmat
  have hDDet : Dmat.det = v.t * v.r * v.s := by unfold Dmat Mat3.det; ring1
  have hM3Det : M3.det ≠ 0 := by
    dsimp only [M3]; rw [Mat3.det_mul, hDDet]
    exact ExplicitField.mul_ne_zero hM2Det
      (ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero hvt hvr) hvs)
  have hβ3 : β2 * v.r ^ 2 ≠ 0 :=
    ExplicitField.mul_ne_zero hβ2 (ExplicitField.square_nonzero_of_nonzero hvr)
  have hCong3 : Sym3.congruence M3 C.mat = Sym3.scale (β2 * v.r ^ 2) (stdJPos K) := by
    have hComp : Sym3.congruence M3 C.mat = Sym3.congruence Dmat (Sym3.congruence M2 C.mat) := by
      have hFinal : (Sym3.congruence M3 C.mat).toMat3 =
          (Sym3.congruence Dmat (Sym3.congruence M2 C.mat)).toMat3 := by
        rw [Sym3.congruence_toMat3, Sym3.congruence_toMat3, Sym3.congruence_toMat3]
        dsimp only [M3]
        rw [Mat3.transpose_mul, Mat3.mul_assoc, Mat3.mul_assoc, Mat3.mul_assoc]
      exact Sym3.ext (congrArg Mat3.a00 hFinal) (congrArg Mat3.a01 hFinal) (congrArg Mat3.a02 hFinal)
        (congrArg Mat3.a11 hFinal) (congrArg Mat3.a12 hFinal) (congrArg Mat3.a22 hFinal)
    rw [hComp, hCong2]
    unfold Sym3.congruence Sym3.scale stdJPos Sym3.bform Sym3.mulVec Vec3.dot Dmat
    exact Sym3.ext (by ring1) (by ring1) (by rw [← hConicV]; ring1)
      (by ring1) (by ring1) (by ring1)
  refine ⟨M3, β2 * v.r ^ 2, v.t, v.s * k2, hM3Det, hβ3, hvt,
    ExplicitField.mul_ne_zero hvs hk2, hCong3, ?_, ?_, ?_⟩
  · dsimp only [M3]; rw [Mat3.mulVec_mul]
    have hD0 : Dmat.mulVec ⟨1, 0, 0⟩ = Vec3.scale v.t ⟨1, 0, 0⟩ := by
      unfold Dmat Mat3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hD0, Mat3.mulVec_scale, hM2_0]
  · dsimp only [M3]; rw [Mat3.mulVec_mul]
    have hD2 : Dmat.mulVec ⟨0, 0, 1⟩ = Vec3.scale v.s ⟨0, 0, 1⟩ := by
      unfold Dmat Mat3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hD2, Mat3.mulVec_scale, hM2_2, Vec3.scale_scale]
  · dsimp only [M3]; rw [Mat3.mulVec_mul]
    have hD111 : Dmat.mulVec ⟨1, 1, 1⟩ = v := by
      unfold Dmat Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hD111, hM2v]


end

end Purelib.Geometry.Poncelet
