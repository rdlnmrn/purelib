module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Curves.Elliptic.Associativity
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Projective.Plane.Parametrization
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Poncelet's General Pencil Theorem and Poncelet Commutativity

Formalizes variable mixed `m`-gons inscribed in a smooth conic `C` (matrix `A`) whose `i`-th side
is tangent to an oriented smooth conic `D_{λ_i} = λ_i A + B` in a smooth pencil `(C, D)`.
Defines the intrinsic double cover `PencilState C D` (`P ∈ C`, `η² = -det(B) · Pᵀ B P`), the
coordinate-free difference map `pencilDiff : PencilState C D → PencilState C D → Point E_pencil`,
proves the exact cocycle identity `pencilDiff s₁ s₂ + pencilDiff s₂ s₃ = pencilDiff s₁ s₃` via
explicit 2-point and 3-point canonical conic frames, proves that every oriented pencil conic step
`pencilStep P_λ` acts as translation by `P_λ` on `E_pencil(C, D)`, and deduces **Poncelet
Commutativity** (`T_{P₂} ∘ T_{P₁} ≃ T_{P₁} ∘ T_{P₂}`) and **Poncelet's General Pencil Closure
Theorem** (`pencilWalk steps s ≃ s ↔ ∑ P_{λ_i} = 𝒪`).
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Data.List.Reverse (reverse_cons)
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
private theorem vecRatio_of_scale [DecidableEq K] {u v : Vec3 K} {c : K}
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
private theorem eq_of_scale_eq [DecidableEq K] {a b : K} {v : Vec3 K}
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
private theorem exists_scale_of_cross_eq_zero [DecidableEq K] {u v : Vec3 K}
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
private theorem cross_adj_mulVec_prop [DecidableEq K] (D : Sym3 K) (P ℓ : Vec3 K)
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
private theorem bform_ne_zero_of_ne [DecidableEq K] (C : SmoothConic K) {P Q : P2Point K}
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
private theorem canon_chord_onCurve (b00 b01 b02 b11 b12 b22 e1 e2 : K)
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
private theorem canon_tan_onCurve (hTwo : (2 : K) ≠ 0) (b00 b01 b02 b11 b12 b22 e1 : K)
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
private theorem canon_disc_zero_of_b00_b01_zero (b02 b11 b12 b22 : K)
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
private theorem canon_cocycle_tan [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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
private theorem canon_cocycle_distinct [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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
private theorem mat3_transpose_cross_mulVec (M : Mat3 K) (u v : Vec3 K) :
    M.transpose.mulVec (Vec3.cross (M.mulVec u) (M.mulVec v)) =
      Vec3.scale M.det (Vec3.cross u v) := by
  unfold Mat3.transpose Mat3.mulVec Vec3.cross Mat3.det Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Congruence-scaling invariance of `(pencilA1, pencilA2, pencilA3)`:
if `Mᵀ A M = β • stdJPos` (`M.det ≠ 0`, `β ≠ 0`) and `B' = β⁻¹ • (Mᵀ B M)`, then
`(stdJPos, B')` has the exact same `(a₁, a₂, a₃)` as `(C, D)`! -/
private theorem canon_frame_pencilA_eq (C D : SmoothConic K) (M : Mat3 K) (β : K)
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
private theorem frame2_exists [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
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
private theorem exists_distinct_point_on_conic [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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
private theorem frame3_exists [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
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

/-! ## Coordinate-free `pencilDiff` formulas and congruence/scaling invariance -/

/-- Chord pencil parameter `λ` between two distinct states `(P₁, η₁)` and `(P₂, η₂)`. -/
private def chordLam (C D : SmoothConic K) (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : K :=
  (η₁ * η₂ / D.mat.det - D.mat.bform P₁ P₂) / C.mat.bform P₁ P₂

/-- Chord orientation numerator vector `det(B)⁻¹ • (η₂ (D_λ P₁) + η₁ (D_λ P₂))`. -/
private def chordRhs (C D : SmoothConic K) (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : Vec3 K :=
  let Dlam := Sym3.pencil (chordLam C D P₁ η₁ P₂ η₂) C.mat D.mat
  Vec3.scale D.mat.det⁻¹ (Vec3.add (Vec3.scale η₂ (Dlam.mulVec P₁)) (Vec3.scale η₁ (Dlam.mulVec P₂)))

/-- Chord orientation ratio `r = vecRatio (chordRhs ...) (P₁ × P₂)`. -/
private def chordRatio [DecidableEq K] (C D : SmoothConic K)
    (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : K :=
  vecRatio (chordRhs C D P₁ η₁ P₂ η₂) (Vec3.cross P₁ P₂)

/-- Tangent pencil parameter `λ_tan = (A P)ᵀ B.adj (A P) / (det(A) · Pᵀ B P)`. -/
private def tanLam (C D : SmoothConic K) (P : Vec3 K) : K :=
  D.mat.adj.qform (C.mat.mulVec P) / (C.mat.det * D.mat.qform P)

/-- Tangent orientation ratio `r_tan = vecRatio (P × (D_tan.adj (A P))) (A P) / η`. -/
private def tanRatio [DecidableEq K] (C D : SmoothConic K) (P : Vec3 K) (η : K) : K :=
  let ℓ := C.mat.mulVec P
  let Dlam := Sym3.pencil (tanLam C D P) C.mat D.mat
  vecRatio (Vec3.cross P (Dlam.adj.mulVec ℓ)) ℓ / η

/-- Scaling invariance of `chordLam` and `chordRatio` under `(P_i, η_i) ↦ (c_i P_i, c_i η_i)`. -/
private theorem chord_scale_inv [DecidableEq K] (C D : SmoothConic K)
    {P₁ P₂ : Vec3 K} {η₁ η₂ c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hCross : Vec3.cross P₁ P₂ ≠ Vec3.zero)
    (hBform : C.mat.bform P₁ P₂ ≠ 0)
    (hPar : ∃ r : K, chordRhs C D P₁ η₁ P₂ η₂ = Vec3.scale r (Vec3.cross P₁ P₂)) :
    chordLam C D (Vec3.scale c₁ P₁) (c₁ * η₁) (Vec3.scale c₂ P₂) (c₂ * η₂) =
      chordLam C D P₁ η₁ P₂ η₂ ∧
    chordRatio C D (Vec3.scale c₁ P₁) (c₁ * η₁) (Vec3.scale c₂ P₂) (c₂ * η₂) =
      chordRatio C D P₁ η₁ P₂ η₂ := by
  have hc12 : c₁ * c₂ ≠ 0 := ExplicitField.mul_ne_zero hc₁ hc₂
  have hB1 : C.mat.bform (Vec3.scale c₁ P₁) (Vec3.scale c₂ P₂) = c₁ * c₂ * C.mat.bform P₁ P₂ := by
    unfold Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
  have hB2 : D.mat.bform (Vec3.scale c₁ P₁) (Vec3.scale c₂ P₂) = c₁ * c₂ * D.mat.bform P₁ P₂ := by
    unfold Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
  have hLam : chordLam C D (Vec3.scale c₁ P₁) (c₁ * η₁) (Vec3.scale c₂ P₂) (c₂ * η₂) =
      chordLam C D P₁ η₁ P₂ η₂ := by
    unfold chordLam
    rw [hB1, hB2]
    have hDen : c₁ * c₂ * C.mat.bform P₁ P₂ ≠ 0 := ExplicitField.mul_ne_zero hc12 hBform
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    rw [ExplicitField.div_mul_cancel _ hDen]
    have hNum : c₁ * η₁ * (c₂ * η₂) / D.mat.det = c₁ * c₂ * (η₁ * η₂ / D.mat.det) := by
      apply ExplicitField.eq_of_mul_eq_mul_right D.det_ne_zero
      calc c₁ * η₁ * (c₂ * η₂) / D.mat.det * D.mat.det = c₁ * η₁ * (c₂ * η₂) :=
              ExplicitField.div_mul_cancel _ D.det_ne_zero
        _ = c₁ * c₂ * (η₁ * η₂) := by ring1
        _ = c₁ * c₂ * (η₁ * η₂ / D.mat.det * D.mat.det) := by
              rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
        _ = _ := by ring1
    rw [hNum]
    calc c₁ * c₂ * (η₁ * η₂ / D.mat.det) - c₁ * c₂ * D.mat.bform P₁ P₂
        = c₁ * c₂ * (η₁ * η₂ / D.mat.det - D.mat.bform P₁ P₂) := by ring1
      _ = c₁ * c₂ * ((η₁ * η₂ / D.mat.det - D.mat.bform P₁ P₂) / C.mat.bform P₁ P₂ *
            C.mat.bform P₁ P₂) := by rw [ExplicitField.div_mul_cancel _ hBform]
      _ = _ := by ring1
  refine ⟨hLam, ?_⟩
  rcases hPar with ⟨r, hr⟩
  have hCrSc : Vec3.cross (Vec3.scale c₁ P₁) (Vec3.scale c₂ P₂) =
      Vec3.scale (c₁ * c₂) (Vec3.cross P₁ P₂) := by
    rw [cross_scale_left, cross_scale_right, Vec3.scale_scale]
  have hCrScNe : Vec3.cross (Vec3.scale c₁ P₁) (Vec3.scale c₂ P₂) ≠ Vec3.zero := by
    rw [hCrSc]; exact scale_ne_zero hc12 hCross
  have hRhsSc : chordRhs C D (Vec3.scale c₁ P₁) (c₁ * η₁) (Vec3.scale c₂ P₂) (c₂ * η₂) =
      Vec3.scale (c₁ * c₂) (chordRhs C D P₁ η₁ P₂ η₂) := by
    unfold chordRhs; dsimp only; rw [hLam, Sym3.mulVec_scale, Sym3.mulVec_scale]
    unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  unfold chordRatio
  rw [vecRatio_of_scale hCross hr]
  apply vecRatio_of_scale hCrScNe
  rw [hRhsSc, hr, hCrSc, Vec3.scale_scale, Vec3.scale_scale, mul_comm (c₁ * c₂) r]

/-- Scaling invariance of `tanLam` and `tanRatio` under `(P, η) ↦ (c P, c η)` (`c ≠ 0`). -/
private theorem tan_scale_inv [DecidableEq K] (C D : SmoothConic K)
    {P : Vec3 K} {η c : K} (hc : c ≠ 0) (hP : P ≠ Vec3.zero)
    (hDq : D.mat.qform P ≠ 0) (hη : η ≠ 0)
    (hPar : ∃ μ : K, Vec3.cross P ((Sym3.pencil (tanLam C D P) C.mat D.mat).adj.mulVec
      (C.mat.mulVec P)) = Vec3.scale μ (C.mat.mulVec P)) :
    tanLam C D (Vec3.scale c P) = tanLam C D P ∧
    tanRatio C D (Vec3.scale c P) (c * η) = tanRatio C D P η := by
  have hc2 : c ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hc
  have hLam : tanLam C D (Vec3.scale c P) = tanLam C D P := by
    unfold tanLam
    rw [Sym3.mulVec_scale, Sym3.qform_scale, Sym3.qform_scale]
    have hDen0 : C.mat.det * D.mat.qform P ≠ 0 := ExplicitField.mul_ne_zero C.det_ne_zero hDq
    have hDen : C.mat.det * (c ^ 2 * D.mat.qform P) ≠ 0 := by
      have : C.mat.det * (c ^ 2 * D.mat.qform P) = c ^ 2 * (C.mat.det * D.mat.qform P) := by ring1
      rw [this]; exact ExplicitField.mul_ne_zero hc2 hDen0
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    rw [ExplicitField.div_mul_cancel _ hDen]
    calc c ^ 2 * D.mat.adj.qform (C.mat.mulVec P)
        = c ^ 2 * (D.mat.adj.qform (C.mat.mulVec P) / (C.mat.det * D.mat.qform P) *
            (C.mat.det * D.mat.qform P)) := by rw [ExplicitField.div_mul_cancel _ hDen0]
      _ = _ := by ring1
  refine ⟨hLam, ?_⟩
  rcases hPar with ⟨μ, hμ⟩
  have hℓNe : C.mat.mulVec P ≠ Vec3.zero := Sym3.mulVec_ne_zero C.det_ne_zero hP
  have hℓScNe : C.mat.mulVec (Vec3.scale c P) ≠ Vec3.zero := by
    rw [Sym3.mulVec_scale]; exact scale_ne_zero hc hℓNe
  unfold tanRatio; dsimp only
  rw [hLam, vecRatio_of_scale hℓNe hμ]
  have hCrSc : Vec3.cross (Vec3.scale c P)
        ((Sym3.pencil (tanLam C D P) C.mat D.mat).adj.mulVec (C.mat.mulVec (Vec3.scale c P))) =
      Vec3.scale (c * μ) (C.mat.mulVec (Vec3.scale c P)) := by
    rw [Sym3.mulVec_scale, Sym3.mulVec_scale, cross_scale_left, cross_scale_right, hμ,
      Vec3.scale_scale, Vec3.scale_scale, Vec3.scale_scale]
    exact congrArg (fun k => Vec3.scale k (C.mat.mulVec P)) (by ring1)
  rw [vecRatio_of_scale hℓScNe hCrSc]
  have hcη : c * η ≠ 0 := ExplicitField.mul_ne_zero hc hη
  apply ExplicitField.eq_of_mul_eq_mul_right hcη
  rw [ExplicitField.div_mul_cancel _ hcη]
  calc c * μ = c * (μ / η * η) := by rw [ExplicitField.div_mul_cancel _ hη]
    _ = μ / η * (c * η) := by ring1

/-- Congruence-scaling invariance of chord `(lam, r)`:
if `Mᵀ A M = β • stdJPos`, `B' = β⁻¹ • (Mᵀ B M)`, `P_i = M Q_i`, `e_i = (M.det / β²) * η_i`,
and in the canonical frame `rhs' = r' • (Q₁ × Q₂)`, then in the original frame
`chordLam = lam'`, `chordRhs = r' • (P₁ × P₂)`, and `chordRatio = r'`. -/
private theorem chord_congruence_inv [DecidableEq K] (C D : SmoothConic K)
    (M : Mat3 K) (β : K) (hM : M.det ≠ 0) (hβ : β ≠ 0)
    (hCong : Sym3.congruence M C.mat = Sym3.scale β (stdJPos K))
    (Q₁ Q₂ : Vec3 K) (η₁ η₂ : K)
    (hQCross : Vec3.cross Q₁ Q₂ ≠ Vec3.zero)
    (hJBform : (stdJPos K).bform Q₁ Q₂ ≠ 0)
    (r' : K) :
    let B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
    let e₁ := M.det / β ^ 2 * η₁
    let e₂ := M.det / β ^ 2 * η₂
    let lam' := (e₁ * e₂ / B'.det - B'.bform Q₁ Q₂) / (stdJPos K).bform Q₁ Q₂
    let D'lam := Sym3.pencil lam' (stdJPos K) B'
    Vec3.scale B'.det⁻¹ (Vec3.add (Vec3.scale e₂ (D'lam.mulVec Q₁))
      (Vec3.scale e₁ (D'lam.mulVec Q₂))) = Vec3.scale r' (Vec3.cross Q₁ Q₂) →
    chordLam C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂ = lam' ∧
      chordRhs C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂ =
        Vec3.scale r' (Vec3.cross (M.mulVec Q₁) (M.mulVec Q₂)) ∧
      chordRatio C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂ = r' := by
  intro B' e₁ e₂ lam' D'lam hCanonRhs
  have hβInv : β⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hβ
  have hβ2 : β ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hβ
  have hB'Det : B'.det = β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det := by
    have h0 := pencilDelta0_scale β⁻¹ β⁻¹ (Sym3.congruence M C.mat) (Sym3.congruence M D.mat)
    have hC := pencilDelta0_congruence M C.mat D.mat
    unfold pencilDelta0 at h0 hC
    dsimp only [B']; rw [h0, hC]; ring1
  have hB'DetNe : B'.det ≠ 0 := by
    rw [hB'Det]
    exact ExplicitField.mul_ne_zero
      (ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hβInv 3)
        (ExplicitField.square_nonzero_of_nonzero hM)) D.det_ne_zero
  have hAbf : C.mat.bform (M.mulVec Q₁) (M.mulVec Q₂) = β * (stdJPos K).bform Q₁ Q₂ := by
    rw [← Sym3.bform_congruence, hCong]
    unfold Sym3.scale Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hBbf : B'.bform Q₁ Q₂ = β⁻¹ * D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂) := by
    dsimp only [B']; rw [← Sym3.bform_congruence]
    unfold Sym3.scale Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hββInv : β * β⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hβ
  have hRatEq : e₁ * e₂ / B'.det = β⁻¹ * (η₁ * η₂ / D.mat.det) := by
    apply ExplicitField.eq_of_mul_eq_mul_right hB'DetNe
    rw [ExplicitField.div_mul_cancel _ hB'DetNe, hB'Det]
    have hMβ : (M.det / β ^ 2) * β ^ 2 = M.det := ExplicitField.div_mul_cancel _ hβ2
    have h1 : (M.det / β ^ 2) ^ 2 = M.det ^ 2 * β⁻¹ ^ 4 := by
      apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hβ2)
      calc (M.det / β ^ 2) ^ 2 * (β ^ 2) ^ 2 = (M.det / β ^ 2 * β ^ 2) ^ 2 := by ring1
        _ = M.det ^ 2 := by rw [hMβ]
        _ = M.det ^ 2 * (β * β⁻¹) ^ 4 := by rw [hββInv]; ring1
        _ = M.det ^ 2 * β⁻¹ ^ 4 * (β ^ 2) ^ 2 := by ring1
    calc e₁ * e₂ = (M.det / β ^ 2) ^ 2 * (η₁ * η₂) := by dsimp only [e₁, e₂]; ring1
      _ = M.det ^ 2 * β⁻¹ ^ 4 * (η₁ * η₂ / D.mat.det * D.mat.det) := by
            rw [h1, ExplicitField.div_mul_cancel _ D.det_ne_zero]
      _ = β⁻¹ * (η₁ * η₂ / D.mat.det) * (β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det) := by ring1
  have hLam : chordLam C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂ = lam' := by
    unfold chordLam
    dsimp only [lam']
    rw [hAbf, hBbf, hRatEq]
    have hDen : β * (stdJPos K).bform Q₁ Q₂ ≠ 0 := ExplicitField.mul_ne_zero hβ hJBform
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    rw [ExplicitField.div_mul_cancel _ hDen]
    calc η₁ * η₂ / D.mat.det - D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂)
        = β * (β⁻¹ * (η₁ * η₂ / D.mat.det) - β⁻¹ * D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂)) := by
            calc η₁ * η₂ / D.mat.det - D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂)
                = (β * β⁻¹) * (η₁ * η₂ / D.mat.det - D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂)) := by
                    rw [hββInv]; ring1
              _ = _ := by ring1
      _ = β * ((β⁻¹ * (η₁ * η₂ / D.mat.det) - β⁻¹ * D.mat.bform (M.mulVec Q₁) (M.mulVec Q₂)) /
            (stdJPos K).bform Q₁ Q₂ * (stdJPos K).bform Q₁ Q₂) := by
            rw [ExplicitField.div_mul_cancel _ hJBform]
      _ = _ := by ring1
  have hD'Mul : ∀ v : Vec3 K,
      D'lam.mulVec v = Vec3.scale β⁻¹ (M.transpose.mulVec
        ((Sym3.pencil lam' C.mat D.mat).mulVec (M.mulVec v))) := by
    intro v
    have hD'Eq : D'lam = Sym3.scale β⁻¹ (Sym3.congruence M (Sym3.pencil lam' C.mat D.mat)) := by
      have hCongPen : Sym3.congruence M (Sym3.pencil lam' C.mat D.mat) =
          Sym3.pencil lam' (Sym3.congruence M C.mat) (Sym3.congruence M D.mat) := by
        unfold Sym3.congruence Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot
        exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
      rw [hCongPen, hCong]
      dsimp only [D'lam, B']
      unfold Sym3.pencil Sym3.scale
      exact Sym3.ext
        (by calc lam' * (stdJPos K).a00 + β⁻¹ * (Sym3.congruence M D.mat).a00
              = β⁻¹ * (lam' * (β * (stdJPos K).a00) + (Sym3.congruence M D.mat).a00) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a00 +
                        β⁻¹ * (Sym3.congruence M D.mat).a00 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
        (by calc lam' * (stdJPos K).a01 + β⁻¹ * (Sym3.congruence M D.mat).a01
              = β⁻¹ * (lam' * (β * (stdJPos K).a01) + (Sym3.congruence M D.mat).a01) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a01 +
                        β⁻¹ * (Sym3.congruence M D.mat).a01 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
        (by calc lam' * (stdJPos K).a02 + β⁻¹ * (Sym3.congruence M D.mat).a02
              = β⁻¹ * (lam' * (β * (stdJPos K).a02) + (Sym3.congruence M D.mat).a02) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a02 +
                        β⁻¹ * (Sym3.congruence M D.mat).a02 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
        (by calc lam' * (stdJPos K).a11 + β⁻¹ * (Sym3.congruence M D.mat).a11
              = β⁻¹ * (lam' * (β * (stdJPos K).a11) + (Sym3.congruence M D.mat).a11) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a11 +
                        β⁻¹ * (Sym3.congruence M D.mat).a11 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
        (by calc lam' * (stdJPos K).a12 + β⁻¹ * (Sym3.congruence M D.mat).a12
              = β⁻¹ * (lam' * (β * (stdJPos K).a12) + (Sym3.congruence M D.mat).a12) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a12 +
                        β⁻¹ * (Sym3.congruence M D.mat).a12 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
        (by calc lam' * (stdJPos K).a22 + β⁻¹ * (Sym3.congruence M D.mat).a22
              = β⁻¹ * (lam' * (β * (stdJPos K).a22) + (Sym3.congruence M D.mat).a22) := by
                  calc _ = (β * β⁻¹) * lam' * (stdJPos K).a22 +
                        β⁻¹ * (Sym3.congruence M D.mat).a22 := by rw [hββInv]; ring1
                    _ = _ := by ring1)
    rw [hD'Eq]
    have hSc : ∀ (k : K) (S : Sym3 K) (w : Vec3 K),
        (Sym3.scale k S).mulVec w = Vec3.scale k (S.mulVec w) := by
      intro k S w; unfold Sym3.scale Sym3.mulVec Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hSc, Sym3.congruence_mulVec]
  have hMT : M.transpose.mulVec (chordRhs C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂) =
      M.transpose.mulVec (Vec3.scale r' (Vec3.cross (M.mulVec Q₁) (M.mulVec Q₂))) := by
    rw [Mat3.mulVec_scale, mat3_transpose_cross_mulVec, Vec3.scale_scale, mul_comm r' M.det,
      ← Vec3.scale_scale, ← hCanonRhs]
    rw [hD'Mul Q₁, hD'Mul Q₂]
    unfold chordRhs; rw [hLam]
    have hScEq : M.det * (B'.det⁻¹ * (M.det / β ^ 2 * β⁻¹)) = D.mat.det⁻¹ := by
      have hDen : B'.det * D.mat.det * β ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero hB'DetNe D.det_ne_zero) hβ2
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      have h1 : B'.det⁻¹ * B'.det = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hB'DetNe
      have h2 : D.mat.det⁻¹ * D.mat.det = 1 := by
        rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ D.det_ne_zero
      calc M.det * (B'.det⁻¹ * (M.det / β ^ 2 * β⁻¹)) * (B'.det * D.mat.det * β ^ 2)
          = (B'.det⁻¹ * B'.det) * (M.det * (M.det / β ^ 2 * β ^ 2)) * (β⁻¹ * D.mat.det) := by ring1
        _ = 1 * (M.det * M.det) * (β⁻¹ * D.mat.det) := by
              rw [h1, ExplicitField.div_mul_cancel _ hβ2]
        _ = (β * β⁻¹) ^ 2 * (M.det ^ 2 * β⁻¹ * D.mat.det) := by rw [hββInv]; ring1
        _ = (β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det) * (D.mat.det⁻¹ * D.mat.det) * β ^ 2 := by
              rw [h2]; ring1
        _ = D.mat.det⁻¹ * (B'.det * D.mat.det * β ^ 2) := by rw [← hB'Det]; ring1
    set v₁ := (Sym3.pencil lam' C.mat D.mat).mulVec (M.mulVec Q₁)
    set v₂ := (Sym3.pencil lam' C.mat D.mat).mulVec (M.mulVec Q₂)
    have hLinMT : M.transpose.mulVec (Vec3.scale D.mat.det⁻¹
        (Vec3.add (Vec3.scale η₂ v₁) (Vec3.scale η₁ v₂))) =
        Vec3.scale D.mat.det⁻¹ (Vec3.add (Vec3.scale η₂ (M.transpose.mulVec v₁))
          (Vec3.scale η₁ (M.transpose.mulVec v₂))) := by
      unfold Mat3.mulVec Vec3.scale Vec3.add
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hLinMT, ← hScEq]
    dsimp only [e₁, e₂]
    unfold Vec3.scale Vec3.add
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hRhs : chordRhs C D (M.mulVec Q₁) η₁ (M.mulVec Q₂) η₂ =
      Vec3.scale r' (Vec3.cross (M.mulVec Q₁) (M.mulVec Q₂)) := by
    have hMTDet : M.transpose.det ≠ 0 := by rw [Mat3.det_transpose]; exact hM
    have hAdj := congrArg M.transpose.adj.mulVec hMT
    rw [← Mat3.mulVec_mul, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
      Mat3.mulVec_scale_one] at hAdj
    have hDiv := congrArg (Vec3.scale M.transpose.det⁻¹) hAdj
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm M.transpose.det⁻¹,
      ExplicitField.mul_inv_cancel _ hMTDet, scale_one, scale_one] at hDiv
    exact hDiv
  have hPCrossNe : Vec3.cross (M.mulVec Q₁) (M.mulVec Q₂) ≠ Vec3.zero := by
    intro h0
    have hCr := mat3_transpose_cross_mulVec M Q₁ Q₂
    rw [h0] at hCr
    have hZ : M.transpose.mulVec Vec3.zero = Vec3.zero := by
      unfold Mat3.mulVec Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hZ] at hCr
    exact scale_ne_zero hM hQCross hCr.symm
  refine ⟨hLam, hRhs, ?_⟩
  unfold chordRatio
  exact vecRatio_of_scale hPCrossNe hRhs

/-- Congruence-scaling invariance of tangent `(tanLam, tanRatio)` at `Q₁ = [1,0,0]`:
if `Mᵀ A M = β • stdJPos`, `B' = β⁻¹ • (Mᵀ B M)`, `P = M [1,0,0]`, `e₁ = (M.det / β²) * η ≠ 0`,
then `tanLam C D P = (B'.a00 * B'.a11 - B'.a01²) / (2 * B'.a00)` and
`tanRatio C D P η = (B'.a01 * (B'.a02 + lam) - B'.a00 * B'.a12) / e₁`. -/
private theorem tan_congruence_inv [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (M : Mat3 K) (β : K) (hM : M.det ≠ 0) (hβ : β ≠ 0)
    (hCong : Sym3.congruence M C.mat = Sym3.scale β (stdJPos K))
    (η : K) (hη : η ≠ 0) (hSq : η ^ 2 = -(D.mat.det * D.mat.qform (M.mulVec ⟨1, 0, 0⟩))) :
    let B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
    let e₁ := M.det / β ^ 2 * η
    let lam' := (B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)
    let r' := (B'.a01 * (B'.a02 + lam') - B'.a00 * B'.a12) / e₁
    tanLam C D (M.mulVec ⟨1, 0, 0⟩) = lam' ∧
      Vec3.cross (M.mulVec ⟨1, 0, 0⟩)
        ((Sym3.pencil lam' C.mat D.mat).adj.mulVec (C.mat.mulVec (M.mulVec ⟨1, 0, 0⟩))) =
        Vec3.scale (r' * η) (C.mat.mulVec (M.mulVec ⟨1, 0, 0⟩)) ∧
      tanRatio C D (M.mulVec ⟨1, 0, 0⟩) η = r' := by
  intro B' e₁ lam' r'
  have hβInv : β⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hβ
  have hβ2 : β ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hβ
  have hββInv : β * β⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hβ
  set P := M.mulVec ⟨1, 0, 0⟩
  set ℓ := C.mat.mulVec P
  have hDqNe : D.mat.qform P ≠ 0 := by
    intro h0; rw [h0, mul_zero, neg_zero] at hSq
    exact ExplicitField.square_nonzero_of_nonzero hη hSq
  have hB'00 : B'.a00 = β⁻¹ * D.mat.qform P := by
    have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [← hQ]; dsimp only [B']
    have hSc : (Sym3.scale β⁻¹ (Sym3.congruence M D.mat)).qform ⟨1, 0, 0⟩ =
        β⁻¹ * (Sym3.congruence M D.mat).qform ⟨1, 0, 0⟩ := by
      unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hSc, Sym3.qform_congruence]
  have hB'00Ne : B'.a00 ≠ 0 := by rw [hB'00]; exact ExplicitField.mul_ne_zero hβInv hDqNe
  have hMTℓ : M.transpose.mulVec ℓ = Vec3.scale β ⟨0, 0, 1⟩ := by
    have h := Sym3.congruence_mulVec M C.mat ⟨1, 0, 0⟩
    rw [hCong] at h
    have hLHS : (Sym3.scale β (stdJPos K)).mulVec ⟨1, 0, 0⟩ = Vec3.scale β ⟨0, 0, 1⟩ := by
      unfold Sym3.scale stdJPos Sym3.mulVec Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [← h, hLHS]
  have hMadjT001 : M.adj.transpose.mulVec ⟨0, 0, 1⟩ = Vec3.scale (β⁻¹ * M.det) ℓ := by
    have h1 := congrArg M.adj.transpose.mulVec hMTℓ
    rw [← Mat3.mulVec_mul, Mat3.adj_transpose_mul_transpose, Mat3.mulVec_scale_one, Mat3.mulVec_scale] at h1
    have h2 := congrArg (Vec3.scale β⁻¹) h1
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm β⁻¹ β, hββInv, scale_one] at h2
    exact h2.symm
  have hB'Adj : B'.adj = Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose D.mat.adj) := by
    dsimp only [B']
    have hScAdj : ∀ (k : K) (S : Sym3 K), (Sym3.scale k S).adj = Sym3.scale (k ^ 2) S.adj := by
      intro k S; unfold Sym3.scale Sym3.adj
      exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
    rw [hScAdj, Sym3.adj_congruence]
  have hNum : B'.a00 * B'.a11 - B'.a01 ^ 2 = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform ℓ := by
    have hQ : B'.adj.qform ⟨0, 0, 1⟩ = B'.a00 * B'.a11 - B'.a01 ^ 2 := by
      unfold Sym3.adj Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [← hQ, hB'Adj]
    have hSc : (Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose D.mat.adj)).qform ⟨0, 0, 1⟩ =
        β⁻¹ ^ 2 * (Sym3.congruence M.adj.transpose D.mat.adj).qform ⟨0, 0, 1⟩ := by
      unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hSc, Sym3.qform_congruence, hMadjT001, Sym3.qform_scale]; ring1
  have hADet : M.det ^ 2 * C.mat.det = 2 * β ^ 3 := by
    have h := Sym3.det_congruence M C.mat
    rw [hCong] at h
    have hStd : (Sym3.scale β (stdJPos K)).det = 2 * β ^ 3 := by
      unfold Sym3.scale stdJPos Sym3.det; ring1
    rw [hStd] at h; exact h.symm
  have hLam : tanLam C D P = lam' := by
    unfold tanLam; dsimp only [lam']
    rw [hNum, hB'00]
    have hDen1 : C.mat.det * D.mat.qform P ≠ 0 := ExplicitField.mul_ne_zero C.det_ne_zero hDqNe
    have hDen2 : 2 * (β⁻¹ * D.mat.qform P) ≠ 0 :=
      ExplicitField.mul_ne_zero hTwo (ExplicitField.mul_ne_zero hβInv hDqNe)
    have hDen : (C.mat.det * D.mat.qform P) * (2 * (β⁻¹ * D.mat.qform P)) ≠ 0 :=
      ExplicitField.mul_ne_zero hDen1 hDen2
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    have hLHS : D.mat.adj.qform ℓ / (C.mat.det * D.mat.qform P) *
          ((C.mat.det * D.mat.qform P) * (2 * (β⁻¹ * D.mat.qform P))) =
        D.mat.adj.qform ℓ * (2 * (β⁻¹ * D.mat.qform P)) := by
      calc _ = (D.mat.adj.qform ℓ / (C.mat.det * D.mat.qform P) * (C.mat.det * D.mat.qform P)) *
            (2 * (β⁻¹ * D.mat.qform P)) := by ring1
        _ = _ := by rw [ExplicitField.div_mul_cancel _ hDen1]
    have hRHS : β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform ℓ / (2 * (β⁻¹ * D.mat.qform P)) *
          ((C.mat.det * D.mat.qform P) * (2 * (β⁻¹ * D.mat.qform P))) =
        β⁻¹ ^ 4 * (M.det ^ 2 * C.mat.det) * D.mat.adj.qform ℓ * D.mat.qform P := by
      calc _ = (β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform ℓ / (2 * (β⁻¹ * D.mat.qform P)) *
            (2 * (β⁻¹ * D.mat.qform P))) * (C.mat.det * D.mat.qform P) := by ring1
        _ = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform ℓ * (C.mat.det * D.mat.qform P) := by
              rw [ExplicitField.div_mul_cancel _ hDen2]
        _ = _ := by ring1
    rw [hLHS, hRHS, hADet]
    calc D.mat.adj.qform ℓ * (2 * (β⁻¹ * D.mat.qform P))
        = (β * β⁻¹) ^ 3 * (D.mat.adj.qform ℓ * (2 * (β⁻¹ * D.mat.qform P))) := by rw [hββInv]; ring1
      _ = _ := by ring1
  -- Now prove the tangent cross-product proportionality!
  set Dlam := Sym3.pencil lam' C.mat D.mat
  set D'lam := Sym3.pencil lam' (stdJPos K) B'
  have hD'Eq : D'lam = Sym3.scale β⁻¹ (Sym3.congruence M Dlam) := by
    have hCongPen : Sym3.congruence M Dlam =
        Sym3.pencil lam' (Sym3.congruence M C.mat) (Sym3.congruence M D.mat) := by
      unfold Dlam Sym3.congruence Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot
      exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
    rw [hCongPen, hCong]
    dsimp only [D'lam, B']
    unfold Sym3.pencil Sym3.scale
    have hScEntry : ∀ x y : K, lam' * x + β⁻¹ * y = β⁻¹ * (lam' * (β * x) + y) := fun x y => by
      calc lam' * x + β⁻¹ * y = (β * β⁻¹) * lam' * x + β⁻¹ * y := by rw [hββInv]; ring1
        _ = β⁻¹ * (lam' * (β * x) + y) := by ring1
    exact Sym3.ext (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
      (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
  have hD'Adj : D'lam.adj = Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose Dlam.adj) := by
    rw [hD'Eq]
    have hScAdj : ∀ (k : K) (S : Sym3 K), (Sym3.scale k S).adj = Sym3.scale (k ^ 2) S.adj := by
      intro k S; unfold Sym3.scale Sym3.adj
      exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
    rw [hScAdj, Sym3.adj_congruence]
  have hMD'Adj : M.mulVec (D'lam.adj.mulVec ⟨0, 0, 1⟩) =
      Vec3.scale (β⁻¹ ^ 3 * M.det ^ 2) (Dlam.adj.mulVec ℓ) := by
    rw [hD'Adj]
    have hSc : ∀ (k : K) (S : Sym3 K) (w : Vec3 K),
        (Sym3.scale k S).mulVec w = Vec3.scale k (S.mulVec w) := by
      intro k S w; unfold Sym3.scale Sym3.mulVec Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hSc, Sym3.congruence_mulVec, hMadjT001, Sym3.mulVec_scale, Mat3.mulVec_scale,
      Mat3.mulVec_scale, Mat3.mulVec_scale]
    have hTT : M.adj.transpose.transpose = M.adj := by
      unfold Mat3.transpose; exact Mat3.ext rfl rfl rfl
    rw [hTT, ← Mat3.mulVec_mul, Mat3.mul_adj, Mat3.mulVec_scale_one,
      Vec3.scale_scale, Vec3.scale_scale]
    exact congrArg (fun k => Vec3.scale k (Dlam.adj.mulVec ℓ)) (by ring1)
  have hCanonCross : Vec3.cross ⟨1, 0, 0⟩ (D'lam.adj.mulVec ⟨0, 0, 1⟩) =
      Vec3.scale (B'.a01 * (B'.a02 + lam') - B'.a00 * B'.a12) ⟨0, 0, 1⟩ := by
    have h2b00 : 2 * B'.a00 ≠ 0 := ExplicitField.mul_ne_zero hTwo hB'00Ne
    have h2b00Lam : 2 * B'.a00 * lam' = B'.a00 * B'.a11 - B'.a01 ^ 2 := by
      dsimp only [lam']; rw [mul_comm (2 * B'.a00), ExplicitField.div_mul_cancel _ h2b00]
    have hZero : B'.a00 * (lam' * (-2) + B'.a11) - B'.a01 ^ 2 = 0 := by
      calc B'.a00 * (lam' * (-2) + B'.a11) - B'.a01 ^ 2
          = (B'.a00 * B'.a11 - B'.a01 ^ 2) - 2 * B'.a00 * lam' := by ring1
        _ = (B'.a00 * B'.a11 - B'.a01 ^ 2) - (B'.a00 * B'.a11 - B'.a01 ^ 2) := by rw [h2b00Lam]
        _ = 0 := by ring1
    dsimp only [D'lam]
    unfold Sym3.pencil stdJPos Sym3.adj Sym3.mulVec Vec3.cross Vec3.scale
    apply Vec3.ext <;> dsimp only
    · ring1
    · trans (-(B'.a00 * (lam' * (-2) + B'.a11) - B'.a01 ^ 2))
      · ring1
      · rw [hZero]; ring1
    · ring1
  have hMT : M.transpose.mulVec (Vec3.cross P (Dlam.adj.mulVec ℓ)) =
      M.transpose.mulVec (Vec3.scale (r' * η) ℓ) := by
    have hCr := mat3_transpose_cross_mulVec M ⟨1, 0, 0⟩ (D'lam.adj.mulVec ⟨0, 0, 1⟩)
    rw [hMD'Adj, cross_scale_right, Mat3.mulVec_scale, hCanonCross, Vec3.scale_scale] at hCr
    have he1Ne : e₁ ≠ 0 :=
      ExplicitField.mul_ne_zero (ExplicitField.div_ne_zero hM hβ2) hη
    have hr'e1 : r' * e₁ = B'.a01 * (B'.a02 + lam') - B'.a00 * B'.a12 :=
      ExplicitField.div_mul_cancel _ he1Ne
    rw [Mat3.mulVec_scale, hMTℓ, Vec3.scale_scale]
    have hFac : β⁻¹ ^ 3 * M.det ^ 2 ≠ 0 :=
      ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hβInv 3)
        (ExplicitField.square_nonzero_of_nonzero hM)
    have hEqSc := congrArg (Vec3.scale (β⁻¹ ^ 3 * M.det ^ 2)⁻¹) hCr
    rw [Vec3.scale_scale, mul_comm _ (β⁻¹ ^ 3 * M.det ^ 2),
      ExplicitField.mul_inv_cancel _ hFac, scale_one, Vec3.scale_scale] at hEqSc
    rw [hEqSc]
    congr 1
    apply ExplicitField.eq_of_mul_eq_mul_left hFac
    rw [← mul_assoc, ExplicitField.mul_inv_cancel _ hFac, one_mul, ← hr'e1]
    dsimp only [e₁]
    calc M.det * (r' * (M.det / β ^ 2 * η))
        = r' * η * (M.det * (M.det / β ^ 2)) := by ring1
      _ = r' * η * (M.det * (M.det / β ^ 2) * (β * β⁻¹) ^ 2) := by rw [hββInv]; ring1
      _ = r' * η * (M.det * (M.det / β ^ 2 * β ^ 2) * β⁻¹ ^ 2) := by ring1
      _ = r' * η * (M.det * M.det * β⁻¹ ^ 2) := by rw [ExplicitField.div_mul_cancel _ hβ2]
      _ = β⁻¹ ^ 3 * M.det ^ 2 * (r' * η * β) := by
            calc r' * η * (M.det * M.det * β⁻¹ ^ 2)
                = (β * β⁻¹) * (r' * η * (M.det * M.det * β⁻¹ ^ 2)) := by rw [hββInv]; ring1
              _ = _ := by ring1
  have hCrossEq : Vec3.cross P (Dlam.adj.mulVec ℓ) = Vec3.scale (r' * η) ℓ := by
    have hMTDet : M.transpose.det ≠ 0 := by rw [Mat3.det_transpose]; exact hM
    have hAdj := congrArg M.transpose.adj.mulVec hMT
    rw [← Mat3.mulVec_mul, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
      Mat3.mulVec_scale_one] at hAdj
    have hDiv := congrArg (Vec3.scale M.transpose.det⁻¹) hAdj
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm M.transpose.det⁻¹,
      ExplicitField.mul_inv_cancel _ hMTDet, scale_one, scale_one] at hDiv
    exact hDiv
  have hPNe : P ≠ Vec3.zero := by
    intro h0
    have h1 := congrArg M.adj.mulVec h0
    dsimp only [P] at h1
    rw [← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one] at h1
    have hZ : M.adj.mulVec Vec3.zero = Vec3.zero := by
      unfold Mat3.mulVec Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hZ] at h1
    have hE0 : (⟨1, 0, 0⟩ : Vec3 K) ≠ Vec3.zero := by
      intro h; have h10 : (1 : K) = 0 := congrArg Vec3.t h
      exact C.det_ne_zero (by rw [← mul_one C.mat.det, h10, mul_zero])
    exact scale_ne_zero hM hE0 h1
  have hℓNe : ℓ ≠ Vec3.zero := Sym3.mulVec_ne_zero C.det_ne_zero hPNe
  refine ⟨hLam, hCrossEq, ?_⟩
  unfold tanRatio
  change vecRatio (Vec3.cross P ((Sym3.pencil (tanLam C D P) C.mat D.mat).adj.mulVec ℓ)) ℓ / η = r'
  rw [hLam, vecRatio_of_scale hℓNe hCrossEq]
  apply ExplicitField.eq_of_mul_eq_mul_right hη
  rw [ExplicitField.div_mul_cancel _ hη]

/-- Helper: in canonical frame `A = stdJPos`, `e_i = (M.det / β²) * η_i` satisfies
`e_i² = -(B'.det * B'.qform Q_i)`. -/
private theorem canon_eta_sq (C D : SmoothConic K) (M : Mat3 K) (β : K)
    (_hM : M.det ≠ 0) (hβ : β ≠ 0) (Q : Vec3 K) (η : K)
    (hSq : η ^ 2 = -(D.mat.det * D.mat.qform (M.mulVec Q))) :
    (M.det / β ^ 2 * η) ^ 2 =
      -((Sym3.scale β⁻¹ (Sym3.congruence M D.mat)).det *
        (Sym3.scale β⁻¹ (Sym3.congruence M D.mat)).qform Q) := by
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  have hβ2 : β ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hβ
  have hββInv : β * β⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hβ
  have hB'Det : B'.det = β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det := by
    have h0 := pencilDelta0_scale β⁻¹ β⁻¹ (Sym3.congruence M C.mat) (Sym3.congruence M D.mat)
    have hC := pencilDelta0_congruence M C.mat D.mat
    unfold pencilDelta0 at h0 hC
    dsimp only [B']; rw [h0, hC]; ring1
  have hB'Q : B'.qform Q = β⁻¹ * D.mat.qform (M.mulVec Q) := by
    dsimp only [B']; rw [← Sym3.qform_congruence]
    unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hMβ : (M.det / β ^ 2) ^ 2 = M.det ^ 2 * β⁻¹ ^ 4 := by
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hβ2)
    calc (M.det / β ^ 2) ^ 2 * (β ^ 2) ^ 2 = (M.det / β ^ 2 * β ^ 2) ^ 2 := by ring1
      _ = M.det ^ 2 := by rw [ExplicitField.div_mul_cancel _ hβ2]
      _ = M.det ^ 2 * (β * β⁻¹) ^ 4 := by rw [hββInv]; ring1
      _ = _ := by ring1
  rw [hB'Det, hB'Q]
  calc (M.det / β ^ 2 * η) ^ 2 = (M.det / β ^ 2) ^ 2 * η ^ 2 := by ring1
    _ = (M.det ^ 2 * β⁻¹ ^ 4) * -(D.mat.det * D.mat.qform (M.mulVec Q)) := by rw [hMβ, hSq]
    _ = -(β⁻¹ ^ 3 * M.det ^ 2 * D.mat.det * (β⁻¹ * D.mat.qform (M.mulVec Q))) := by ring1

/-- Canonical RHS identity for pair `([1,0,0], [0,0,1])`. -/
private theorem canon_rhs_12 (B : Sym3 K) (e1 e2 : K) (hDet : B.det ≠ 0)
    (he1 : e1 ^ 2 = -(B.det * B.a00)) (he2 : e2 ^ 2 = -(B.det * B.a22)) :
    let lam := (e1 * e2 / B.det - B.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) / (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩
    let Dlam := Sym3.pencil lam (stdJPos K) B
    Vec3.scale B.det⁻¹ (Vec3.add (Vec3.scale e2 (Dlam.mulVec ⟨1, 0, 0⟩))
      (Vec3.scale e1 (Dlam.mulVec ⟨0, 0, 1⟩))) =
      Vec3.scale (-(e2 * B.a01 + e1 * B.a12) / B.det) (Vec3.cross ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) := by
  intro lam Dlam
  have hLam : lam = e1 * e2 / B.det - B.a02 := by
    dsimp only [lam]
    have hJ : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = 1 := by
      unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
    have hB : B.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = B.a02 := by
      unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hJ, hB]
    have h1 : (1 : K) ≠ 0 := fun h => hDet (by rw [← mul_one B.det, h, mul_zero])
    apply ExplicitField.eq_of_mul_eq_mul_right h1
    rw [ExplicitField.div_mul_cancel _ h1, mul_one]
  have hLamD : lam * B.det = e1 * e2 - B.a02 * B.det := by
    rw [hLam]; calc (e1 * e2 / B.det - B.a02) * B.det = e1 * e2 / B.det * B.det - B.a02 * B.det := by ring1
      _ = _ := by rw [ExplicitField.div_mul_cancel _ hDet]
  have hInvD : B.det⁻¹ * B.det = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hDet
  have hDivEq : ∀ x : K, B.det⁻¹ * x = x / B.det := by
    intro x; apply ExplicitField.eq_of_mul_eq_mul_right hDet
    rw [ExplicitField.div_mul_cancel _ hDet]; calc B.det⁻¹ * x * B.det = (B.det⁻¹ * B.det) * x := by ring1
      _ = 1 * x := by rw [hInvD]
      _ = x := by ring1
  dsimp only [Dlam]
  unfold Sym3.pencil stdJPos Sym3.mulVec Vec3.scale Vec3.add Vec3.cross
  apply Vec3.ext <;> dsimp only
  · apply ExplicitField.eq_of_mul_eq_mul_right hDet
    calc B.det⁻¹ * (e2 * ((lam * 0 + B.a00) * 1 + (lam * 0 + B.a01) * 0 + (lam * 1 + B.a02) * 0) +
            e1 * ((lam * 0 + B.a00) * 0 + (lam * 0 + B.a01) * 0 + (lam * 1 + B.a02) * 1)) * B.det
        = (B.det⁻¹ * B.det) * (e2 * B.a00 + e1 * (lam + B.a02)) := by ring1
      _ = 1 * (e2 * B.a00 + e1 * (lam + B.a02)) := by rw [hInvD]
      _ = (e2 * (B.det * B.a00) + e1 * (lam * B.det + B.a02 * B.det)) / B.det := by
            apply ExplicitField.eq_of_mul_eq_mul_right hDet
            rw [ExplicitField.div_mul_cancel _ hDet]; ring1
      _ = (e2 * (-e1 ^ 2) + e1 * (e1 * e2 - B.a02 * B.det + B.a02 * B.det)) / B.det := by
            rw [hLamD, show B.det * B.a00 = -e1 ^ 2 from by rw [he1]; ring1]
      _ = 0 / B.det := by congr 1; ring1
      _ = -(e2 * B.a01 + e1 * B.a12) / B.det * (0 * 1 - 0 * 0) * B.det := by
            have : (0 : K) / B.det = 0 := by
              apply ExplicitField.eq_of_mul_eq_mul_right hDet
              rw [ExplicitField.div_mul_cancel _ hDet, zero_mul]
            rw [this]; ring1
  · calc B.det⁻¹ * (e2 * ((lam * 0 + B.a01) * 1 + (lam * -2 + B.a11) * 0 + (lam * 0 + B.a12) * 0) +
            e1 * ((lam * 0 + B.a01) * 0 + (lam * -2 + B.a11) * 0 + (lam * 0 + B.a12) * 1))
        = B.det⁻¹ * (e2 * B.a01 + e1 * B.a12) := by ring1
      _ = (e2 * B.a01 + e1 * B.a12) / B.det := hDivEq _
      _ = -(e2 * B.a01 + e1 * B.a12) / B.det * (0 * 0 - 1 * 1) := by
            apply ExplicitField.eq_of_mul_eq_mul_right hDet
            calc (e2 * B.a01 + e1 * B.a12) / B.det * B.det = e2 * B.a01 + e1 * B.a12 :=
                    ExplicitField.div_mul_cancel _ hDet
              _ = -(-(e2 * B.a01 + e1 * B.a12)) := by ring1
              _ = -(-(e2 * B.a01 + e1 * B.a12) / B.det * B.det) := by
                    rw [ExplicitField.div_mul_cancel _ hDet]
              _ = _ := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hDet
    calc B.det⁻¹ * (e2 * ((lam * 1 + B.a02) * 1 + (lam * 0 + B.a12) * 0 + (lam * 0 + B.a22) * 0) +
            e1 * ((lam * 1 + B.a02) * 0 + (lam * 0 + B.a12) * 0 + (lam * 0 + B.a22) * 1)) * B.det
        = (B.det⁻¹ * B.det) * (e2 * (lam + B.a02) + e1 * B.a22) := by ring1
      _ = 1 * (e2 * (lam + B.a02) + e1 * B.a22) := by rw [hInvD]
      _ = (e2 * (lam * B.det + B.a02 * B.det) + e1 * (B.det * B.a22)) / B.det := by
            apply ExplicitField.eq_of_mul_eq_mul_right hDet
            rw [ExplicitField.div_mul_cancel _ hDet]; ring1
      _ = (e2 * (e1 * e2 - B.a02 * B.det + B.a02 * B.det) + e1 * (-e2 ^ 2)) / B.det := by
            rw [hLamD, show B.det * B.a22 = -e2 ^ 2 from by rw [he2]; ring1]
      _ = 0 / B.det := by congr 1; ring1
      _ = -(e2 * B.a01 + e1 * B.a12) / B.det * (1 * 0 - 0 * 0) * B.det := by
            have : (0 : K) / B.det = 0 := by
              apply ExplicitField.eq_of_mul_eq_mul_right hDet
              rw [ExplicitField.div_mul_cancel _ hDet, zero_mul]
            rw [this]; ring1

/-- Canonical RHS identity for pair `([0,0,1], [1,1,1])`. -/
private theorem canon_rhs_23 (B : Sym3 K) (e2 e3 : K) (hDet : B.det ≠ 0)
    (he2 : e2 ^ 2 = -(B.det * B.a22))
    (he3 : e3 ^ 2 = -(B.det * (B.a00 + B.a11 + B.a22 + 2 * (B.a01 + B.a02 + B.a12)))) :
    let lam := (e2 * e3 / B.det - B.bform ⟨0, 0, 1⟩ ⟨1, 1, 1⟩) / (stdJPos K).bform ⟨0, 0, 1⟩ ⟨1, 1, 1⟩
    let Dlam := Sym3.pencil lam (stdJPos K) B
    let r23 := (e2 * (B.a01 + 2 * B.a02 + B.a11 + 3 * B.a12 + 2 * B.a22) +
      e3 * (B.a12 + 2 * B.a22)) / B.det
    lam = e2 * e3 / B.det - (B.a02 + B.a12 + B.a22) ∧
      Vec3.scale B.det⁻¹ (Vec3.add (Vec3.scale e3 (Dlam.mulVec ⟨0, 0, 1⟩))
        (Vec3.scale e2 (Dlam.mulVec ⟨1, 1, 1⟩))) =
        Vec3.scale r23 (Vec3.cross ⟨0, 0, 1⟩ ⟨1, 1, 1⟩) := by
  intro lam Dlam r23
  have hLam : lam = e2 * e3 / B.det - (B.a02 + B.a12 + B.a22) := by
    dsimp only [lam]
    have hJ : (stdJPos K).bform ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ = 1 := by
      unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
    have hB : B.bform ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ = B.a02 + B.a12 + B.a22 := by
      unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hJ, hB]
    have h1 : (1 : K) ≠ 0 := fun h => hDet (by rw [← mul_one B.det, h, mul_zero])
    apply ExplicitField.eq_of_mul_eq_mul_right h1
    rw [ExplicitField.div_mul_cancel _ h1, mul_one]
  refine ⟨hLam, ?_⟩
  have hLamD : lam * B.det = e2 * e3 - (B.a02 + B.a12 + B.a22) * B.det := by
    rw [hLam]
    calc (e2 * e3 / B.det - (B.a02 + B.a12 + B.a22)) * B.det
        = e2 * e3 / B.det * B.det - (B.a02 + B.a12 + B.a22) * B.det := by ring1
      _ = _ := by rw [ExplicitField.div_mul_cancel _ hDet]
  have hInvD : B.det⁻¹ * B.det = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hDet
  have hd2 : B.det ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hDet
  have hr23D : r23 * B.det = e2 * (B.a01 + 2 * B.a02 + B.a11 + 3 * B.a12 + 2 * B.a22) +
      e3 * (B.a12 + 2 * B.a22) := ExplicitField.div_mul_cancel _ hDet
  dsimp only [Dlam]
  unfold Sym3.pencil stdJPos Sym3.mulVec Vec3.scale Vec3.add Vec3.cross
  apply Vec3.ext <;> dsimp only
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 0 + B.a00) * 0 + (lam * 0 + B.a01) * 0 + (lam * 1 + B.a02) * 1) +
            e2 * ((lam * 0 + B.a00) * 1 + (lam * 0 + B.a01) * 1 + (lam * 1 + B.a02) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * (lam * B.det + B.a02 * B.det) +
            e2 * ((B.a00 + B.a01 + B.a02) * B.det + lam * B.det)) := by ring1
      _ = 1 * (e3 * (e2 * e3 - (B.a02 + B.a12 + B.a22) * B.det + B.a02 * B.det) +
            e2 * ((B.a00 + B.a01 + B.a02) * B.det +
              (e2 * e3 - (B.a02 + B.a12 + B.a22) * B.det))) := by rw [hInvD, hLamD]
      _ = e2 * e3 ^ 2 + e3 * e2 ^ 2 +
            B.det * (-e3 * (B.a12 + B.a22) + e2 * (B.a00 + B.a01 - B.a12 - B.a22)) := by ring1
      _ = e2 * -(B.det * (B.a00 + B.a11 + B.a22 + 2 * (B.a01 + B.a02 + B.a12))) +
            e3 * -(B.det * B.a22) +
            B.det * (-e3 * (B.a12 + B.a22) + e2 * (B.a00 + B.a01 - B.a12 - B.a22)) := by
              rw [he2, he3]
      _ = -(r23 * B.det) * B.det := by rw [hr23D]; ring1
      _ = r23 * (0 * 1 - 1 * 1) * B.det ^ 2 := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 0 + B.a01) * 0 + (lam * -2 + B.a11) * 0 + (lam * 0 + B.a12) * 1) +
            e2 * ((lam * 0 + B.a01) * 1 + (lam * -2 + B.a11) * 1 + (lam * 0 + B.a12) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * B.a12 * B.det +
            e2 * ((B.a01 + B.a11 + B.a12) * B.det - 2 * (lam * B.det))) := by ring1
      _ = 1 * (e3 * B.a12 * B.det + e2 * ((B.a01 + B.a11 + B.a12) * B.det -
            2 * (e2 * e3 - (B.a02 + B.a12 + B.a22) * B.det))) := by rw [hInvD, hLamD]
      _ = -2 * e3 * e2 ^ 2 +
            B.det * (e3 * B.a12 + e2 * (B.a01 + 2 * B.a02 + B.a11 + 3 * B.a12 + 2 * B.a22)) := by
              ring1
      _ = -2 * e3 * -(B.det * B.a22) +
            B.det * (e3 * B.a12 + e2 * (B.a01 + 2 * B.a02 + B.a11 + 3 * B.a12 + 2 * B.a22)) := by
              rw [he2]
      _ = (r23 * B.det) * B.det := by rw [hr23D]; ring1
      _ = r23 * (1 * 1 - 1 * 0) * B.det ^ 2 := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 1 + B.a02) * 0 + (lam * 0 + B.a12) * 0 + (lam * 0 + B.a22) * 1) +
            e2 * ((lam * 1 + B.a02) * 1 + (lam * 0 + B.a12) * 1 + (lam * 0 + B.a22) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * B.a22 * B.det +
            e2 * ((B.a02 + B.a12 + B.a22) * B.det + lam * B.det)) := by ring1
      _ = 1 * (e3 * B.a22 * B.det + e2 * ((B.a02 + B.a12 + B.a22) * B.det +
            (e2 * e3 - (B.a02 + B.a12 + B.a22) * B.det))) := by rw [hInvD, hLamD]
      _ = e3 * (B.det * B.a22 + e2 ^ 2) := by ring1
      _ = e3 * (B.det * B.a22 + -(B.det * B.a22)) := by rw [he2]
      _ = r23 * (0 * 1 - 1 * 0) * B.det ^ 2 := by ring1

/-- Canonical RHS identity for pair `([1,0,0], [1,1,1])`. -/
private theorem canon_rhs_13 (B : Sym3 K) (e1 e3 : K) (hDet : B.det ≠ 0)
    (he1 : e1 ^ 2 = -(B.det * B.a00))
    (he3 : e3 ^ 2 = -(B.det * (B.a00 + B.a11 + B.a22 + 2 * (B.a01 + B.a02 + B.a12)))) :
    let lam := (e1 * e3 / B.det - B.bform ⟨1, 0, 0⟩ ⟨1, 1, 1⟩) / (stdJPos K).bform ⟨1, 0, 0⟩ ⟨1, 1, 1⟩
    let Dlam := Sym3.pencil lam (stdJPos K) B
    let r13 := -(e1 * (2 * B.a00 + 3 * B.a01 + 2 * B.a02 + B.a11 + B.a12) +
      e3 * (2 * B.a00 + B.a01)) / B.det
    lam = e1 * e3 / B.det - (B.a00 + B.a01 + B.a02) ∧
      Vec3.scale B.det⁻¹ (Vec3.add (Vec3.scale e3 (Dlam.mulVec ⟨1, 0, 0⟩))
        (Vec3.scale e1 (Dlam.mulVec ⟨1, 1, 1⟩))) =
        Vec3.scale r13 (Vec3.cross ⟨1, 0, 0⟩ ⟨1, 1, 1⟩) := by
  intro lam Dlam r13
  have hLam : lam = e1 * e3 / B.det - (B.a00 + B.a01 + B.a02) := by
    dsimp only [lam]
    have hJ : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨1, 1, 1⟩ = 1 := by
      unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
    have hB : B.bform ⟨1, 0, 0⟩ ⟨1, 1, 1⟩ = B.a00 + B.a01 + B.a02 := by
      unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hJ, hB]
    have h1 : (1 : K) ≠ 0 := fun h => hDet (by rw [← mul_one B.det, h, mul_zero])
    apply ExplicitField.eq_of_mul_eq_mul_right h1
    rw [ExplicitField.div_mul_cancel _ h1, mul_one]
  refine ⟨hLam, ?_⟩
  have hLamD : lam * B.det = e1 * e3 - (B.a00 + B.a01 + B.a02) * B.det := by
    rw [hLam]
    calc (e1 * e3 / B.det - (B.a00 + B.a01 + B.a02)) * B.det
        = e1 * e3 / B.det * B.det - (B.a00 + B.a01 + B.a02) * B.det := by ring1
      _ = _ := by rw [ExplicitField.div_mul_cancel _ hDet]
  have hInvD : B.det⁻¹ * B.det = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hDet
  have hd2 : B.det ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hDet
  have hr13D : r13 * B.det = -(e1 * (2 * B.a00 + 3 * B.a01 + 2 * B.a02 + B.a11 + B.a12) +
      e3 * (2 * B.a00 + B.a01)) := ExplicitField.div_mul_cancel _ hDet
  dsimp only [Dlam]
  unfold Sym3.pencil stdJPos Sym3.mulVec Vec3.scale Vec3.add Vec3.cross
  apply Vec3.ext <;> dsimp only
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 0 + B.a00) * 1 + (lam * 0 + B.a01) * 0 + (lam * 1 + B.a02) * 0) +
            e1 * ((lam * 0 + B.a00) * 1 + (lam * 0 + B.a01) * 1 + (lam * 1 + B.a02) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * B.a00 * B.det +
            e1 * ((B.a00 + B.a01 + B.a02) * B.det + lam * B.det)) := by ring1
      _ = 1 * (e3 * B.a00 * B.det + e1 * ((B.a00 + B.a01 + B.a02) * B.det +
            (e1 * e3 - (B.a00 + B.a01 + B.a02) * B.det))) := by rw [hInvD, hLamD]
      _ = e3 * (B.det * B.a00 + e1 ^ 2) := by ring1
      _ = e3 * (B.det * B.a00 + -(B.det * B.a00)) := by rw [he1]
      _ = r13 * (0 * 1 - 1 * 0) * B.det ^ 2 := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 0 + B.a01) * 1 + (lam * -2 + B.a11) * 0 + (lam * 0 + B.a12) * 0) +
            e1 * ((lam * 0 + B.a01) * 1 + (lam * -2 + B.a11) * 1 + (lam * 0 + B.a12) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * B.a01 * B.det +
            e1 * ((B.a01 + B.a11 + B.a12) * B.det - 2 * (lam * B.det))) := by ring1
      _ = 1 * (e3 * B.a01 * B.det + e1 * ((B.a01 + B.a11 + B.a12) * B.det -
            2 * (e1 * e3 - (B.a00 + B.a01 + B.a02) * B.det))) := by rw [hInvD, hLamD]
      _ = -2 * e3 * e1 ^ 2 +
            B.det * (e3 * B.a01 + e1 * (2 * B.a00 + 3 * B.a01 + 2 * B.a02 + B.a11 + B.a12)) := by
              ring1
      _ = -2 * e3 * -(B.det * B.a00) +
            B.det * (e3 * B.a01 + e1 * (2 * B.a00 + 3 * B.a01 + 2 * B.a02 + B.a11 + B.a12)) := by
              rw [he1]
      _ = -(r13 * B.det) * B.det := by rw [hr13D]; ring1
      _ = r13 * (0 * 1 - 1 * 1) * B.det ^ 2 := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hd2
    calc B.det⁻¹ * (e3 * ((lam * 1 + B.a02) * 1 + (lam * 0 + B.a12) * 0 + (lam * 0 + B.a22) * 0) +
            e1 * ((lam * 1 + B.a02) * 1 + (lam * 0 + B.a12) * 1 + (lam * 0 + B.a22) * 1)) * B.det ^ 2
        = (B.det⁻¹ * B.det) * (e3 * (lam * B.det + B.a02 * B.det) +
            e1 * ((B.a02 + B.a12 + B.a22) * B.det + lam * B.det)) := by ring1
      _ = 1 * (e3 * (e1 * e3 - (B.a00 + B.a01 + B.a02) * B.det + B.a02 * B.det) +
            e1 * ((B.a02 + B.a12 + B.a22) * B.det +
              (e1 * e3 - (B.a00 + B.a01 + B.a02) * B.det))) := by rw [hInvD, hLamD]
      _ = e1 * e3 ^ 2 + e3 * e1 ^ 2 +
            B.det * (-e3 * (B.a00 + B.a01) + e1 * (-B.a00 - B.a01 + B.a12 + B.a22)) := by ring1
      _ = e1 * -(B.det * (B.a00 + B.a11 + B.a22 + 2 * (B.a01 + B.a02 + B.a12))) +
            e3 * -(B.det * B.a00) +
            B.det * (-e3 * (B.a00 + B.a01) + e1 * (-B.a00 - B.a01 + B.a12 + B.a22)) := by
              rw [he1, he3]
      _ = (r13 * B.det) * B.det := by rw [hr13D]; ring1
      _ = r13 * (1 * 1 - 1 * 0) * B.det ^ 2 := by ring1

/-! ## Intrinsic difference map `pencilDiff` and exact cocycle theorem -/

/-- For any two states `s₁, s₂` with distinct points on `C` (`2 ≠ 0`), the chord vector `chordRhs`
is proportional to `P₁ × P₂` and `(a₃ λ, a₃ r)` lies on `pencilCurve C D hSm`. -/
private theorem pencilDiff_chord_props [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D)
    (s₁ s₂ : PencilState C D) (hNe : ¬ s₁.point.Eq s₂.point) :
    (∃ r : K, chordRhs C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta =
      Vec3.scale r (Vec3.cross s₁.point.coords s₂.point.coords)) ∧
    (pencilA3 C D * chordRatio C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta) ^ 2 =
      (pencilCurve C D hSm).evalCubic
        (pencilA3 C D * chordLam C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta) := by
  rcases frame2_exists hTwo C s₁.onOuter s₂.onOuter hNe with
    ⟨M, β, c₂, hMDet, hβ, hc₂, hCong, hM0, hM2⟩
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
  set e1 := M.det / β ^ 2 * s₁.eta
  set e2 := M.det / β ^ 2 * (c₂ * s₂.eta)
  have he1 : e1 ^ 2 = -(B'.det * B'.a00) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨1, 0, 0⟩ s₁.eta (by rw [hM0]; exact s₁.eta_sq)
    change e1 ^ 2 = -(B'.det * B'.qform ⟨1, 0, 0⟩) at h
    have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have he2 : e2 ^ 2 = -(B'.det * B'.a22) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨0, 0, 1⟩ (c₂ * s₂.eta) (by
      rw [hM2, Sym3.qform_scale]
      calc (c₂ * s₂.eta) ^ 2 = c₂ ^ 2 * s₂.eta ^ 2 := by ring1
        _ = c₂ ^ 2 * -(D.mat.det * D.mat.qform s₂.point.coords) := by
              rw [s₂.eta_sq]; unfold PonceletFlag.tangentDisc; ring1
        _ = -(D.mat.det * (c₂ ^ 2 * D.mat.qform s₂.point.coords)) := by ring1)
    change e2 ^ 2 = -(B'.det * B'.qform ⟨0, 0, 1⟩) at h
    have hQ : B'.qform ⟨0, 0, 1⟩ = B'.a22 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have hQCross : Vec3.cross (⟨1, 0, 0⟩ : Vec3 K) ⟨0, 0, 1⟩ ≠ Vec3.zero := by
    intro h0; have hr := congrArg Vec3.r h0
    unfold Vec3.cross Vec3.zero at hr; dsimp only at hr
    exact C.det_ne_zero (by
      calc C.mat.det = -(C.mat.det * (0 * 0 - 1 * 1)) := by ring1
        _ = -(C.mat.det * 0) := by rw [hr]
        _ = 0 := by ring1)
  have hJ1 : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = 1 := by
    unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hJBNe : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ ≠ 0 := by
    rw [hJ1]; intro h1; exact C.det_ne_zero (by rw [← mul_one C.mat.det, h1, mul_zero])
  have hCanonRhs := canon_rhs_12 B' e1 e2 hB'Det he1 he2
  rcases chord_congruence_inv C D M β hMDet hβ hCong ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ s₁.eta (c₂ * s₂.eta)
      hQCross hJBNe (-(e2 * B'.a01 + e1 * B'.a12) / B'.det) hCanonRhs with
    ⟨hLamSc, hRhsSc, hRatSc⟩
  rw [hM0, hM2] at hLamSc hRhsSc hRatSc
  have hCrossNe : Vec3.cross s₁.point.coords s₂.point.coords ≠ Vec3.zero := fun hZ =>
    hNe ((projEq_iff_cross_eq_zero s₁.point.nonzero s₂.point.nonzero).mpr hZ)
  have hOneNe : (1 : K) ≠ 0 := fun h1 => C.det_ne_zero (by rw [← mul_one C.mat.det, h1, mul_zero])
  have hPar : ∃ r : K, chordRhs C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta =
      Vec3.scale r (Vec3.cross s₁.point.coords s₂.point.coords) := by
    refine ⟨-(e2 * B'.a01 + e1 * B'.a12) / B'.det, ?_⟩
    have hRhs0 : chordRhs C D s₁.point.coords s₁.eta (Vec3.scale c₂ s₂.point.coords) (c₂ * s₂.eta) =
        Vec3.scale c₂ (chordRhs C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta) := by
      have hLam0 : chordLam C D s₁.point.coords s₁.eta (Vec3.scale c₂ s₂.point.coords) (c₂ * s₂.eta) =
          chordLam C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta := by
        have hB1 : C.mat.bform s₁.point.coords (Vec3.scale c₂ s₂.point.coords) =
            c₂ * C.mat.bform s₁.point.coords s₂.point.coords := by
          unfold Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
        have hB2 : D.mat.bform s₁.point.coords (Vec3.scale c₂ s₂.point.coords) =
            c₂ * D.mat.bform s₁.point.coords s₂.point.coords := by
          unfold Sym3.bform Sym3.mulVec Vec3.dot Vec3.scale; ring1
        unfold chordLam; rw [hB1, hB2]
        have hBf := bform_ne_zero_of_ne C s₁.onOuter s₂.onOuter hNe
        have hDen := ExplicitField.mul_ne_zero hc₂ hBf
        apply ExplicitField.eq_of_mul_eq_mul_right hDen
        rw [ExplicitField.div_mul_cancel _ hDen]
        have hNum : s₁.eta * (c₂ * s₂.eta) / D.mat.det = c₂ * (s₁.eta * s₂.eta / D.mat.det) := by
          apply ExplicitField.eq_of_mul_eq_mul_right D.det_ne_zero
          rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
          calc s₁.eta * (c₂ * s₂.eta) = c₂ * (s₁.eta * s₂.eta / D.mat.det * D.mat.det) := by
                  rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]; ring1
            _ = _ := by ring1
        rw [hNum]
        calc c₂ * (s₁.eta * s₂.eta / D.mat.det) - c₂ * D.mat.bform s₁.point.coords s₂.point.coords
            = c₂ * ((s₁.eta * s₂.eta / D.mat.det - D.mat.bform s₁.point.coords s₂.point.coords) /
                C.mat.bform s₁.point.coords s₂.point.coords *
                C.mat.bform s₁.point.coords s₂.point.coords) := by
                rw [ExplicitField.div_mul_cancel _ hBf]; ring1
          _ = _ := by ring1
      unfold chordRhs; dsimp only; rw [hLam0, Sym3.mulVec_scale]
      unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hRhs0, cross_scale_right, Vec3.scale_scale, mul_comm _ c₂, ← Vec3.scale_scale] at hRhsSc
    have hDiv := congrArg (Vec3.scale c₂⁻¹) hRhsSc
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm c₂⁻¹ c₂,
      ExplicitField.mul_inv_cancel _ hc₂, scale_one, scale_one] at hDiv
    exact hDiv
  have hSc := chord_scale_inv C D hOneNe hc₂ hCrossNe (bform_ne_zero_of_ne C s₁.onOuter s₂.onOuter hNe) hPar
  rw [scale_one, one_mul] at hSc
  refine ⟨hPar, ?_⟩
  rw [← hSc.1, ← hSc.2, hLamSc, hRatSc]
  have hLamSimp : (e1 * e2 / B'.det - B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) /
      (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = e1 * e2 / B'.det - B'.a02 := by
    rw [hJ1]
    have hB : B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = B'.a02 := by
      unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hB]; apply ExplicitField.eq_of_mul_eq_mul_right hOneNe
    rw [ExplicitField.div_mul_cancel _ hOneNe, mul_one]
  rw [hLamSimp]
  unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only
  rw [← ha1, ← ha2, ← ha3]
  exact canon_chord_onCurve B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 e2 hB'Det he1 he2

/-- For any state `s` with `s.eta ≠ 0` (`2 ≠ 0`), the tangent cross product is proportional to
`C.mat P` and `(a₃ λ_tan, a₃ r_tan)` lies on `pencilCurve C D hSm`. -/
private theorem pencilDiff_tan_props [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D)
    (s : PencilState C D) (hη : s.eta ≠ 0) :
    (∃ μ : K, Vec3.cross s.point.coords
      ((Sym3.pencil (tanLam C D s.point.coords) C.mat D.mat).adj.mulVec
        (C.mat.mulVec s.point.coords)) = Vec3.scale μ (C.mat.mulVec s.point.coords)) ∧
    (pencilA3 C D * tanRatio C D s.point.coords s.eta) ^ 2 =
      (pencilCurve C D hSm).evalCubic (pencilA3 C D * tanLam C D s.point.coords) := by
  rcases exists_distinct_point_on_conic hTwo C s.point s.onOuter with ⟨P₂, hP₂On, hNe⟩
  rcases frame2_exists hTwo C s.onOuter hP₂On hNe with ⟨M, β, _, hMDet, hβ, _, hCong, hM0, _⟩
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
  set e1 := M.det / β ^ 2 * s.eta
  have he1 : e1 ^ 2 = -(B'.det * B'.a00) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨1, 0, 0⟩ s.eta (by rw [hM0]; exact s.eta_sq)
    change e1 ^ 2 = -(B'.det * B'.qform ⟨1, 0, 0⟩) at h
    have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have he1Ne : e1 ≠ 0 :=
    ExplicitField.mul_ne_zero
      (ExplicitField.div_ne_zero hMDet (ExplicitField.square_nonzero_of_nonzero hβ)) hη
  rcases tan_congruence_inv hTwo C D M β hMDet hβ hCong s.eta hη (by rw [hM0]; exact s.eta_sq) with
    ⟨hLam, hCr, hRat⟩
  rw [hM0] at hLam hCr hRat
  refine ⟨⟨_, by rw [hLam]; exact hCr⟩, ?_⟩
  rw [hLam, hRat]
  unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only
  rw [← ha1, ← ha2, ← ha3]
  exact canon_tan_onCurve hTwo B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 hB'Det he1 he1Ne

/-- Decidable check for `PencilState.Eq`: `P₁ ≃ₚ P₂` and `η₁ = c * η₂` where `P₁ = c • P₂`. -/
@[expose] def PencilState.beq [DecidableEq K] {C D : SmoothConic K}
    (s₁ s₂ : PencilState C D) : Bool :=
  s₁.point.beq s₂.point && decide (s₁.eta = vecRatio s₁.point.coords s₂.point.coords * s₂.eta)

/-- `PencilState.beq` decides `PencilState.Eq`. -/
theorem PencilState.beq_eq_true_iff [DecidableEq K] {C D : SmoothConic K}
    (s₁ s₂ : PencilState C D) : s₁.beq s₂ = true ↔ s₁.Eq s₂ := by
  unfold beq Eq
  constructor
  · intro h
    cases hb : s₁.point.beq s₂.point with
    | false => rw [hb] at h; exact Bool.noConfusion h
    | true =>
        rw [hb] at h
        have hP := (P2Point.beq_eq_true_iff _ _).mp hb
        rcases hP with ⟨c, hc, hEq⟩
        have hRat : vecRatio s₁.point.coords s₂.point.coords = c := vecRatio_of_scale s₂.point.nonzero hEq
        have hEta : s₁.eta = vecRatio s₁.point.coords s₂.point.coords * s₂.eta :=
          of_decide_eq_true h
        rw [hRat] at hEta
        exact ⟨c, hc, hEq, hEta⟩
  · rintro ⟨c, hc, hEq, hEta⟩
    have hb : s₁.point.beq s₂.point = true := (P2Point.beq_eq_true_iff _ _).mpr ⟨c, hc, hEq⟩
    have hRat : vecRatio s₁.point.coords s₂.point.coords = c := vecRatio_of_scale s₂.point.nonzero hEq
    rw [hb, hRat]
    exact decide_eq_true hEta

/-- Coordinate-free difference map `pencilDiff : PencilState C D → PencilState C D → Point E_pencil`
assigning to every pair of oriented states `(s₁, s₂)` the exact elliptic-curve translation
element on `pencilCurve C D hSm` sending `s₁` to `s₂`. -/
def pencilDiff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D)
    (s₁ s₂ : PencilState C D) : Point (pencilCurve C D hSm) :=
  if hEq : s₁.beq s₂ = true then
    .zero
  else if hPt : s₁.point.beq s₂.point = true then
    have hη : s₁.eta ≠ 0 := by
      intro h0
      apply hEq
      apply (PencilState.beq_eq_true_iff s₁ s₂).mpr
      rcases (P2Point.beq_eq_true_iff _ _).mp hPt with ⟨c, hc, hP⟩
      have hSq2 : s₂.eta ^ 2 = 0 := by
        have h1 := s₁.eta_sq
        rw [h0, PonceletFlag.tangentDisc, hP, Sym3.qform_scale] at h1
        have hc2 : c ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hc
        have hD : D.mat.det * D.mat.qform s₂.point.coords = 0 := by
          apply ExplicitField.eq_zero_of_mul_eq_zero_left hc2
          calc c ^ 2 * (D.mat.det * D.mat.qform s₂.point.coords)
              = -(-(D.mat.det * (c ^ 2 * D.mat.qform s₂.point.coords))) := by ring1
            _ = -(0 ^ 2) := by rw [← h1]
            _ = 0 := by ring1
        rw [s₂.eta_sq, PonceletFlag.tangentDisc, hD]; ring1
      have hη2 : s₂.eta = 0 := by
        by_cases h : s₂.eta = 0; exact h
        exact False.elim (ExplicitField.square_nonzero_of_nonzero h hSq2)
      exact ⟨c, hc, hP, by rw [h0, hη2]; ring1⟩
    .affine (pencilA3 C D * tanLam C D s₁.point.coords)
      (pencilA3 C D * tanRatio C D s₁.point.coords s₁.eta)
      (pencilDiff_tan_props hTwo C D hSm s₁ hη).2
  else
    have hNe : ¬ s₁.point.Eq s₂.point := fun h => hPt ((P2Point.beq_eq_true_iff _ _).mpr h)
    .affine (pencilA3 C D * chordLam C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta)
      (pencilA3 C D * chordRatio C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta)
      (pencilDiff_chord_props hTwo C D hSm s₁ s₂ hNe).2

/-- `pencilDiff s₁ s₂ = 𝒪 ↔ s₁.Eq s₂`. -/
theorem pencilDiff_eq_zero_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D) (s₁ s₂ : PencilState C D) :
    pencilDiff hTwo C D hSm s₁ s₂ = .zero ↔ s₁.Eq s₂ := by
  unfold pencilDiff
  by_cases hEq : s₁.beq s₂ = true
  · rw [dite_eq_left hEq]
    exact ⟨fun _ => (PencilState.beq_eq_true_iff s₁ s₂).mp hEq, fun _ => rfl⟩
  · rw [dite_eq_right hEq]
    by_cases hPt : s₁.point.beq s₂.point = true
    · rw [dite_eq_left hPt]
      exact ⟨(fun h => by cases h),
        fun h => False.elim (hEq ((PencilState.beq_eq_true_iff s₁ s₂).mpr h))⟩
    · rw [dite_eq_right hPt]
      exact ⟨(fun h => by cases h),
        fun h => False.elim (hEq ((PencilState.beq_eq_true_iff s₁ s₂).mpr h))⟩

/-- `pencilDiff` respects projective equivalence `PencilState.Eq` in both arguments. -/
theorem pencilDiff_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D)
    {s₁ s₁' s₂ s₂' : PencilState C D} (h₁ : s₁.Eq s₁') (h₂ : s₂.Eq s₂') :
    pencilDiff hTwo C D hSm s₁ s₂ = pencilDiff hTwo C D hSm s₁' s₂' := by
  have hEqIff : s₁.beq s₂ = true ↔ s₁'.beq s₂' = true :=
    Iff.trans (PencilState.beq_eq_true_iff s₁ s₂)
      (Iff.trans ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩
        (PencilState.beq_eq_true_iff s₁' s₂').symm)
  have hPtIff : s₁.point.beq s₂.point = true ↔ s₁'.point.beq s₂'.point = true := by
    rcases h₁ with ⟨c₁, hc₁, hP₁, _⟩; rcases h₂ with ⟨c₂, hc₂, hP₂, _⟩
    have hp1 : s₁.point.Eq s₁'.point := ⟨c₁, hc₁, hP₁⟩
    have hp2 : s₂.point.Eq s₂'.point := ⟨c₂, hc₂, hP₂⟩
    exact Iff.trans (P2Point.beq_eq_true_iff s₁.point s₂.point)
      (Iff.trans ⟨fun h => hp1.symm.trans (h.trans hp2), fun h => hp1.trans (h.trans hp2.symm)⟩
        (P2Point.beq_eq_true_iff s₁'.point s₂'.point).symm)
  unfold pencilDiff
  by_cases hEq : s₁.beq s₂ = true
  · rw [dite_eq_left hEq, dite_eq_left (hEqIff.mp hEq)]
  · rw [dite_eq_right hEq, dite_eq_right (fun h => hEq (hEqIff.mpr h))]
    rcases h₁ with ⟨c₁, hc₁, hP₁, hE₁⟩
    rcases h₂ with ⟨c₂, hc₂, hP₂, hE₂⟩
    by_cases hPt : s₁.point.beq s₂.point = true
    · rw [dite_eq_left hPt, dite_eq_left (hPtIff.mp hPt)]
      have hη' : s₁'.eta ≠ 0 := by
        intro h0; apply hEq; apply hEqIff.mpr; apply (PencilState.beq_eq_true_iff _ _).mpr
        rcases (P2Point.beq_eq_true_iff _ _).mp (hPtIff.mp hPt) with ⟨c, hc, hP⟩
        have hSq2 : s₂'.eta ^ 2 = 0 := by
          have h1 := s₁'.eta_sq; rw [h0, PonceletFlag.tangentDisc, hP, Sym3.qform_scale] at h1
          have hc2 := ExplicitField.square_nonzero_of_nonzero hc
          have hD : D.mat.det * D.mat.qform s₂'.point.coords = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left hc2
            calc c ^ 2 * (D.mat.det * D.mat.qform s₂'.point.coords)
                = -(-(D.mat.det * (c ^ 2 * D.mat.qform s₂'.point.coords))) := by ring1
              _ = -(0 ^ 2) := by rw [← h1]
              _ = 0 := by ring1
          rw [s₂'.eta_sq, PonceletFlag.tangentDisc, hD]; ring1
        have hη2 : s₂'.eta = 0 := by
          by_cases h : s₂'.eta = 0; exact h
          exact False.elim (ExplicitField.square_nonzero_of_nonzero h hSq2)
        exact ⟨c, hc, hP, by rw [h0, hη2]; ring1⟩
      have hDq' : D.mat.qform s₁'.point.coords ≠ 0 := by
        intro h0; have h := s₁'.eta_sq; rw [PonceletFlag.tangentDisc, h0, mul_zero, neg_zero] at h
        exact ExplicitField.square_nonzero_of_nonzero hη' h
      have hSc := tan_scale_inv C D hc₁ s₁'.point.nonzero hDq' hη'
        (pencilDiff_tan_props hTwo C D hSm s₁' hη').1
      apply Point.affine_ext
      · rw [hP₁, hSc.1]
      · rw [hP₁, hE₁, hSc.2]
    · rw [dite_eq_right hPt, dite_eq_right (fun h => hPt (hPtIff.mpr h))]
      have hNe' : ¬ s₁'.point.Eq s₂'.point := fun h =>
        hPt (hPtIff.mpr ((P2Point.beq_eq_true_iff _ _).mpr h))
      have hCross' : Vec3.cross s₁'.point.coords s₂'.point.coords ≠ Vec3.zero := fun hZ =>
        hNe' ((projEq_iff_cross_eq_zero s₁'.point.nonzero s₂'.point.nonzero).mpr hZ)
      have hSc := chord_scale_inv C D hc₁ hc₂ hCross'
        (bform_ne_zero_of_ne C s₁'.onOuter s₂'.onOuter hNe')
        (pencilDiff_chord_props hTwo C D hSm s₁' s₂' hNe').1
      apply Point.affine_ext
      · rw [hP₁, hE₁, hP₂, hE₂, hSc.1]
      · rw [hP₁, hE₁, hP₂, hE₂, hSc.2]

/-- Antisymmetry of `pencilDiff`: `pencilDiff s₂ s₁ = -(pencilDiff s₁ s₂)`. -/
theorem pencilDiff_antisymm [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D) (s₁ s₂ : PencilState C D) :
    pencilDiff hTwo C D hSm s₂ s₁ = (pencilDiff hTwo C D hSm s₁ s₂).neg := by
  have hEqIff : s₂.beq s₁ = true ↔ s₁.beq s₂ = true :=
    Iff.trans (PencilState.beq_eq_true_iff s₂ s₁)
      (Iff.trans ⟨PencilState.Eq.symm, PencilState.Eq.symm⟩ (PencilState.beq_eq_true_iff s₁ s₂).symm)
  have hPtIff : s₂.point.beq s₁.point = true ↔ s₁.point.beq s₂.point = true :=
    Iff.trans (P2Point.beq_eq_true_iff s₂.point s₁.point)
      (Iff.trans ⟨P2Point.Eq.symm, P2Point.Eq.symm⟩ (P2Point.beq_eq_true_iff s₁.point s₂.point).symm)
  unfold pencilDiff
  by_cases hEq : s₁.beq s₂ = true
  · rw [dite_eq_left hEq, dite_eq_left (hEqIff.mpr hEq)]; rfl
  · rw [dite_eq_right hEq, dite_eq_right (fun h => hEq (hEqIff.mp h))]
    by_cases hPt : s₁.point.beq s₂.point = true
    · rw [dite_eq_left hPt, dite_eq_left (hPtIff.mpr hPt)]
      rcases (P2Point.beq_eq_true_iff _ _).mp hPt with ⟨c, hc, hP⟩
      have hη1 : s₁.eta ≠ 0 := by
        intro h0; apply hEq; apply (PencilState.beq_eq_true_iff _ _).mpr
        have hSq2 : s₂.eta ^ 2 = 0 := by
          have h1 := s₁.eta_sq; rw [h0, PonceletFlag.tangentDisc, hP, Sym3.qform_scale] at h1
          have hD : D.mat.det * D.mat.qform s₂.point.coords = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.square_nonzero_of_nonzero hc)
            calc c ^ 2 * (D.mat.det * D.mat.qform s₂.point.coords)
                = -(-(D.mat.det * (c ^ 2 * D.mat.qform s₂.point.coords))) := by ring1
              _ = -(0 ^ 2) := by rw [← h1]
              _ = 0 := by ring1
          rw [s₂.eta_sq, PonceletFlag.tangentDisc, hD]; ring1
        have hη2 : s₂.eta = 0 := by
          by_cases h : s₂.eta = 0; exact h
          exact False.elim (ExplicitField.square_nonzero_of_nonzero h hSq2)
        exact ⟨c, hc, hP, by rw [h0, hη2]; ring1⟩
      -- Since P₁ = c P₂ and s₁ ≠ s₂, we must have η₁ = -(c * η₂)!
      have hηRel : s₁.eta = -(c * s₂.eta) := by
        have hSqEq : (s₁.eta - c * s₂.eta) * (s₁.eta + c * s₂.eta) = 0 := by
          have h1 := s₁.eta_sq; have h2 := s₂.eta_sq
          rw [PonceletFlag.tangentDisc, hP, Sym3.qform_scale] at h1
          rw [PonceletFlag.tangentDisc] at h2
          calc (s₁.eta - c * s₂.eta) * (s₁.eta + c * s₂.eta) = s₁.eta ^ 2 - c ^ 2 * s₂.eta ^ 2 := by ring1
            _ = -(D.mat.det * (c ^ 2 * D.mat.qform s₂.point.coords)) -
                c ^ 2 * -(D.mat.det * D.mat.qform s₂.point.coords) := by rw [h1, h2]
            _ = 0 := by ring1
        have hSubNe : s₁.eta - c * s₂.eta ≠ 0 := by
          intro h0; apply hEq; apply (PencilState.beq_eq_true_iff _ _).mpr
          refine ⟨c, hc, hP, ?_⟩
          calc s₁.eta = (s₁.eta - c * s₂.eta) + c * s₂.eta := by ring1
            _ = 0 + c * s₂.eta := by rw [h0]
            _ = c * s₂.eta := by ring1
        have hAdd0 := ExplicitField.eq_zero_of_mul_eq_zero_left hSubNe hSqEq
        calc s₁.eta = (s₁.eta + c * s₂.eta) - c * s₂.eta := by ring1
          _ = 0 - c * s₂.eta := by rw [hAdd0]
          _ = -(c * s₂.eta) := by ring1
      have hη2 : s₂.eta ≠ 0 := by
        intro h0; apply hη1; rw [hηRel, h0]; ring1
      have hDq2 : D.mat.qform s₂.point.coords ≠ 0 := by
        intro h0; have h := s₂.eta_sq; rw [PonceletFlag.tangentDisc, h0, mul_zero, neg_zero] at h
        exact ExplicitField.square_nonzero_of_nonzero hη2 h
      have hSc := tan_scale_inv C D hc s₂.point.nonzero hDq2 hη2
        (pencilDiff_tan_props hTwo C D hSm s₂ hη2).1
      apply Point.affine_ext
      · rw [hP, hSc.1]
      · rw [hP, hηRel]
        have hNegRat : tanRatio C D (Vec3.scale c s₂.point.coords) (-(c * s₂.eta)) =
            -(tanRatio C D (Vec3.scale c s₂.point.coords) (c * s₂.eta)) := by
          unfold tanRatio
          have hDen := ExplicitField.mul_ne_zero hc hη2
          have hNegDen := ExplicitField.neg_ne_zero_of_ne_zero hDen
          apply ExplicitField.eq_of_mul_eq_mul_right hDen
          calc _ = -(_ / -(c * s₂.eta) * -(c * s₂.eta)) := by ring1
            _ = -_ := by rw [ExplicitField.div_mul_cancel _ hNegDen]
            _ = -(_ / (c * s₂.eta) * (c * s₂.eta)) := by rw [ExplicitField.div_mul_cancel _ hDen]
            _ = _ := by ring1
        rw [hNegRat, hSc.2]; ring1
    · rw [dite_eq_right hPt, dite_eq_right (fun h => hPt (hPtIff.mp h))]
      have hNe : ¬ s₁.point.Eq s₂.point := fun h => hPt ((P2Point.beq_eq_true_iff _ _).mpr h)
      have hCrossNe : Vec3.cross s₁.point.coords s₂.point.coords ≠ Vec3.zero := fun hZ =>
        hNe ((projEq_iff_cross_eq_zero s₁.point.nonzero s₂.point.nonzero).mpr hZ)
      have hLamSym : chordLam C D s₂.point.coords s₂.eta s₁.point.coords s₁.eta =
          chordLam C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta := by
        unfold chordLam
        rw [D.mat.bform_symm s₂.point.coords s₁.point.coords,
          C.mat.bform_symm s₂.point.coords s₁.point.coords, mul_comm s₂.eta s₁.eta]
      rcases (pencilDiff_chord_props hTwo C D hSm s₁ s₂ hNe).1 with ⟨r, hr⟩
      have hRhsSym : chordRhs C D s₂.point.coords s₂.eta s₁.point.coords s₁.eta =
          chordRhs C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta := by
        unfold chordRhs; rw [hLamSym]
        unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hCrAnti : Vec3.cross s₂.point.coords s₁.point.coords =
          Vec3.scale (-1) (Vec3.cross s₁.point.coords s₂.point.coords) := by
        unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hCr21Ne : Vec3.cross s₂.point.coords s₁.point.coords ≠ Vec3.zero := by
        rw [hCrAnti]
        have hm1 : (-1 : K) ≠ 0 := by
          intro h0; exact C.det_ne_zero (by
            calc C.mat.det = -(C.mat.det * -1) := by ring1
              _ = -(C.mat.det * 0) := by rw [h0]
              _ = 0 := by ring1)
        exact scale_ne_zero hm1 hCrossNe
      have hRat12 : chordRatio C D s₁.point.coords s₁.eta s₂.point.coords s₂.eta = r :=
        vecRatio_of_scale hCrossNe hr
      have hRat21 : chordRatio C D s₂.point.coords s₂.eta s₁.point.coords s₁.eta = -r := by
        unfold chordRatio; rw [hRhsSym, hr]
        apply vecRatio_of_scale hCr21Ne
        rw [hCrAnti, Vec3.scale_scale]
        exact congrArg (fun k => Vec3.scale k (Vec3.cross s₁.point.coords s₂.point.coords)) (by ring1)
      apply Point.affine_ext
      · rw [hLamSym]
      · rw [hRat12, hRat21]; ring1

/-- **Exact Elliptic Cocycle Theorem**: for EVERY three oriented states `s₁, s₂, s₃` on
`PencilState C D` (whether points coincide or are distinct!),
`pencilDiff s₁ s₂ + pencilDiff s₂ s₃ = pencilDiff s₁ s₃` in `Point (pencilCurve C D hSm)`. -/
theorem pencilDiff_add [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D)
    (s₁ s₂ s₃ : PencilState C D) :
    Point.add (pencilDiff hTwo C D hSm s₁ s₂) (pencilDiff hTwo C D hSm s₂ s₃) =
      pencilDiff hTwo C D hSm s₁ s₃ := by
  -- Trivial coincidence cases first (using decidable `beq`, zero classical choice!):
  by_cases hb12 : s₁.beq s₂ = true
  · have h12 : s₁.Eq s₂ := (PencilState.beq_eq_true_iff s₁ s₂).mp hb12
    rw [(pencilDiff_eq_zero_iff hTwo C D hSm s₁ s₂).mpr h12, Point.zero_add]
    exact pencilDiff_congr hTwo C D hSm h12.symm (PencilState.Eq.refl s₃)
  have h12 : ¬ s₁.Eq s₂ := fun h => hb12 ((PencilState.beq_eq_true_iff s₁ s₂).mpr h)
  by_cases hb23 : s₂.beq s₃ = true
  · have h23 : s₂.Eq s₃ := (PencilState.beq_eq_true_iff s₂ s₃).mp hb23
    rw [(pencilDiff_eq_zero_iff hTwo C D hSm s₂ s₃).mpr h23, Point.add_zero]
    exact pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₁) h23
  have h23 : ¬ s₂.Eq s₃ := fun h => hb23 ((PencilState.beq_eq_true_iff s₂ s₃).mpr h)
  by_cases hb13 : s₁.beq s₃ = true
  · have h13 : s₁.Eq s₃ := (PencilState.beq_eq_true_iff s₁ s₃).mp hb13
    rw [(pencilDiff_eq_zero_iff hTwo C D hSm s₁ s₃).mpr h13,
      pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₂) h13.symm,
      pencilDiff_antisymm hTwo C D hSm s₁ s₂, Point.add_neg_cancel]
  have h13 : ¬ s₁.Eq s₃ := fun h => hb13 ((PencilState.beq_eq_true_iff s₁ s₃).mpr h)
  -- Helper: tangent cocycle when s₁.point ≃ₚ s₂.point (so s₂ ≃ s₁.neg, s₁.eta ≠ 0) and ¬ s₁.point ≃ₚ s₃.point:
  have hTanCocycle : ∀ (u v : PencilState C D), u.eta ≠ 0 → ¬ u.point.Eq v.point →
      Point.add (pencilDiff hTwo C D hSm u u.neg) (pencilDiff hTwo C D hSm u.neg v) =
        pencilDiff hTwo C D hSm u v := by
    intro u v huη hNe
    rcases frame2_exists hTwo C u.onOuter v.onOuter hNe with
      ⟨M, β, c₂, hMDet, hβ, hc₂, hCong, hM0, hM2⟩
    set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
    rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
    set e1 := M.det / β ^ 2 * u.eta
    set e2 := M.det / β ^ 2 * (c₂ * v.eta)
    have he1 : e1 ^ 2 = -(B'.det * B'.a00) := by
      have h := canon_eta_sq C D M β hMDet hβ ⟨1, 0, 0⟩ u.eta (by rw [hM0]; exact u.eta_sq)
      change e1 ^ 2 = -(B'.det * B'.qform ⟨1, 0, 0⟩) at h
      have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [hQ] at h; exact h
    have he2 : e2 ^ 2 = -(B'.det * B'.a22) := by
      have h := canon_eta_sq C D M β hMDet hβ ⟨0, 0, 1⟩ (c₂ * v.eta) (by
        rw [hM2, Sym3.qform_scale]
        calc (c₂ * v.eta) ^ 2 = c₂ ^ 2 * v.eta ^ 2 := by ring1
          _ = c₂ ^ 2 * -(D.mat.det * D.mat.qform v.point.coords) := by
                rw [v.eta_sq]; unfold PonceletFlag.tangentDisc; ring1
          _ = -(D.mat.det * (c₂ ^ 2 * D.mat.qform v.point.coords)) := by ring1)
      change e2 ^ 2 = -(B'.det * B'.qform ⟨0, 0, 1⟩) at h
      have hQ : B'.qform ⟨0, 0, 1⟩ = B'.a22 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
      rw [hQ] at h; exact h
    have he1Ne : e1 ≠ 0 :=
      ExplicitField.mul_ne_zero
        (ExplicitField.div_ne_zero hMDet (ExplicitField.square_nonzero_of_nonzero hβ)) huη
    have hOneNe : (1 : K) ≠ 0 := fun h1 => C.det_ne_zero (by rw [← mul_one C.mat.det, h1, mul_zero])
    have hQCross : Vec3.cross (⟨1, 0, 0⟩ : Vec3 K) ⟨0, 0, 1⟩ ≠ Vec3.zero := by
      intro h0; have hr := congrArg Vec3.r h0; unfold Vec3.cross Vec3.zero at hr; dsimp only at hr
      exact C.det_ne_zero (by
        calc C.mat.det = -(C.mat.det * (0 * 0 - 1 * 1)) := by ring1
          _ = -(C.mat.det * 0) := by rw [hr]
          _ = 0 := by ring1)
    have hJ1 : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = 1 := by
      unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
    have hJBNe : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ ≠ 0 := by rw [hJ1]; exact hOneNe
    -- Compute all three pencilDiffs via canonical frame!
    have hUUnegNe : ¬ u.Eq u.neg := by
      rintro ⟨c, hc, hP, hE⟩
      have hc1 : c = 1 :=
        eq_of_scale_eq u.point.nonzero (by rw [scale_one]; exact hP.symm)
      rw [hc1] at hE; dsimp only [PencilState.neg] at hE
      have h2u : 2 * u.eta = 0 := by
        calc 2 * u.eta = u.eta + u.eta := by ring1
          _ = 1 * -u.eta + u.eta := by rw [← hE]
          _ = 0 := by ring1
      exact ExplicitField.mul_ne_zero hTwo huη h2u
    have hD1 : pencilDiff hTwo C D hSm u u.neg =
        .affine (pencilA3 C D * ((B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)))
          (pencilA3 C D * ((B'.a01 * (B'.a02 + (B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)) -
            B'.a00 * B'.a12) / e1))
          (by rw [← ha3]; unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only
              rw [← ha1, ← ha2, ← ha3]
              exact canon_tan_onCurve hTwo B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 hB'Det he1 he1Ne) := by
      unfold pencilDiff
      rw [dite_eq_right (fun h => hUUnegNe ((PencilState.beq_eq_true_iff _ _).mp h)),
        dite_eq_left ((P2Point.beq_eq_true_iff u.point u.neg.point).mpr (P2Point.Eq.refl u.point))]
      rcases tan_congruence_inv hTwo C D M β hMDet hβ hCong u.eta huη (by rw [hM0]; exact u.eta_sq) with
        ⟨hL, _, hR⟩
      rw [hM0] at hL hR
      exact Point.affine_ext (by rw [hL]) (by rw [hR])
    have hChordEval : ∀ (w : PencilState C D), w.point = u.point →
        ∀ (hewSq : (M.det / β ^ 2 * w.eta) ^ 2 = -(B'.det * B'.a00)),
        pencilDiff hTwo C D hSm w v =
          .affine (pencilA3 C D * ((M.det / β ^ 2 * w.eta) * e2 / B'.det - B'.a02))
            (pencilA3 C D * (-(e2 * B'.a01 + (M.det / β ^ 2 * w.eta) * B'.a12) / B'.det))
            (by rw [← ha3]; unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only
                rw [← ha1, ← ha2, ← ha3]
                exact canon_chord_onCurve B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22
                  (M.det / β ^ 2 * w.eta) e2 hB'Det hewSq he2) := by
      intro w hwPt hewSq
      set ew := M.det / β ^ 2 * w.eta
      have hwNe : ¬ w.point.Eq v.point := by rw [hwPt]; exact hNe
      have hwEq : ¬ w.Eq v := fun ⟨c, hc, hP, _⟩ => hwNe ⟨c, hc, hP⟩
      unfold pencilDiff
      rw [dite_eq_right (fun h => hwEq ((PencilState.beq_eq_true_iff _ _).mp h)),
        dite_eq_right (fun h => hwNe ((P2Point.beq_eq_true_iff _ _).mp h))]
      have hCrossNe : Vec3.cross w.point.coords v.point.coords ≠ Vec3.zero := fun hZ =>
        hwNe ((projEq_iff_cross_eq_zero w.point.nonzero v.point.nonzero).mpr hZ)
      have hSc := chord_scale_inv C D hOneNe hc₂ hCrossNe
        (bform_ne_zero_of_ne C w.onOuter v.onOuter hwNe)
        (pencilDiff_chord_props hTwo C D hSm w v hwNe).1
      rw [scale_one, one_mul] at hSc
      have hCanon := canon_rhs_12 B' ew e2 hB'Det hewSq he2
      rcases chord_congruence_inv C D M β hMDet hβ hCong ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ w.eta (c₂ * v.eta)
          hQCross hJBNe (-(e2 * B'.a01 + ew * B'.a12) / B'.det) hCanon with ⟨hL, _, hR⟩
      rw [hM0, ← hwPt, hM2] at hL hR
      have hLamSimp : (ew * e2 / B'.det - B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) /
          (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = ew * e2 / B'.det - B'.a02 := by
        rw [hJ1]
        have hB : B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = B'.a02 := by
          unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
        rw [hB]; apply ExplicitField.eq_of_mul_eq_mul_right hOneNe
        rw [ExplicitField.div_mul_cancel _ hOneNe, mul_one]
      exact Point.affine_ext (by rw [← hSc.1, hL, hLamSimp]) (by rw [← hSc.2, hR])
    have hD2 := hChordEval u.neg rfl (by
      change (M.det / β ^ 2 * -u.eta) ^ 2 = -(B'.det * B'.a00)
      calc (M.det / β ^ 2 * -u.eta) ^ 2 = e1 ^ 2 := by dsimp only [e1]; ring1
        _ = -(B'.det * B'.a00) := he1)
    have hD3 := hChordEval u rfl he1
    have hNegE1 : M.det / β ^ 2 * u.neg.eta = -e1 := by dsimp only [PencilState.neg, e1]; ring1
    rw [hD1, hD2, hD3]
    -- Re-express using canon_cocycle_tan!
    have hD2' : ∀ hOn, Point.affine (E := pencilCurve C D hSm)
        (pencilA3 C D * (M.det / β ^ 2 * u.neg.eta * e2 / B'.det - B'.a02))
        (pencilA3 C D * (-(e2 * B'.a01 + M.det / β ^ 2 * u.neg.eta * B'.a12) / B'.det)) hOn =
        Point.affine (E := pencilCurve C D hSm)
          (pencilDelta3 (stdJPos K) B' / B'.det * ((-e1) * e2 / B'.det - B'.a02))
          (pencilDelta3 (stdJPos K) B' / B'.det * (-(e2 * B'.a01 + (-e1) * B'.a12) / B'.det))
          (by unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; rw [← ha1, ← ha2, ← ha3]
              exact canon_chord_onCurve B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 (-e1) e2 hB'Det
                (by rw [← he1]; ring1) he2) := fun _ =>
      Point.affine_ext (by rw [ha3, hNegE1]) (by rw [ha3, hNegE1])
    have hD1' : ∀ hOn, Point.affine (E := pencilCurve C D hSm)
        (pencilA3 C D * ((B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)))
        (pencilA3 C D * ((B'.a01 * (B'.a02 + (B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)) -
          B'.a00 * B'.a12) / e1)) hOn =
        Point.affine (E := pencilCurve C D hSm)
          (pencilDelta3 (stdJPos K) B' / B'.det *
            ((B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)))
          (pencilDelta3 (stdJPos K) B' / B'.det *
            ((B'.a01 * (B'.a02 + (B'.a00 * B'.a11 - B'.a01 ^ 2) / (2 * B'.a00)) - B'.a00 * B'.a12) / e1))
          (by unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; rw [← ha1, ← ha2, ← ha3]
              exact canon_tan_onCurve hTwo B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 hB'Det he1 he1Ne) := fun _ =>
      Point.affine_ext (by rw [ha3]) (by rw [ha3])
    have hD3' : ∀ hOn, Point.affine (E := pencilCurve C D hSm)
        (pencilA3 C D * (e1 * e2 / B'.det - B'.a02))
        (pencilA3 C D * (-(e2 * B'.a01 + e1 * B'.a12) / B'.det)) hOn =
        Point.affine (E := pencilCurve C D hSm)
          (pencilDelta3 (stdJPos K) B' / B'.det * (e1 * e2 / B'.det - B'.a02))
          (pencilDelta3 (stdJPos K) B' / B'.det * (-(e2 * B'.a01 + e1 * B'.a12) / B'.det))
          (by unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; rw [← ha1, ← ha2, ← ha3]
              exact canon_chord_onCurve B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 e2 hB'Det he1 he2) := fun _ =>
      Point.affine_ext (by rw [ha3]) (by rw [ha3])
    rw [hD1', hD2', hD3']
    exact canon_cocycle_tan hTwo B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 e2
      hB'Det he1 he2 he1Ne (pencilCurve C D hSm) ha2.symm (by unfold pencilCurve; dsimp only; rw [ha1, ha3])
      (by unfold pencilCurve; dsimp only; rw [ha3]) _ _ _
  -- Helper: if u.point ≃ₚ v.point and ¬ u.Eq v, then v.Eq u.neg and u.eta ≠ 0!
  have hSamePtNeg : ∀ {u v : PencilState C D}, u.point.Eq v.point → ¬ u.Eq v →
      v.Eq u.neg ∧ u.eta ≠ 0 := by
    intro u v ⟨c, hc, hP⟩ hNe
    have hSq : (u.eta - c * v.eta) * (u.eta + c * v.eta) = 0 := by
      have h1 := u.eta_sq; have h2 := v.eta_sq
      rw [PonceletFlag.tangentDisc, hP, Sym3.qform_scale] at h1
      rw [PonceletFlag.tangentDisc] at h2
      calc (u.eta - c * v.eta) * (u.eta + c * v.eta) = u.eta ^ 2 - c ^ 2 * v.eta ^ 2 := by ring1
        _ = -(D.mat.det * (c ^ 2 * D.mat.qform v.point.coords)) -
            c ^ 2 * -(D.mat.det * D.mat.qform v.point.coords) := by rw [h1, h2]
        _ = 0 := by ring1
    have hSubNe : u.eta - c * v.eta ≠ 0 := by
      intro h0; apply hNe; refine ⟨c, hc, hP, ?_⟩
      calc u.eta = (u.eta - c * v.eta) + c * v.eta := by ring1
        _ = 0 + c * v.eta := by rw [h0]
        _ = c * v.eta := by ring1
    have hAdd0 := ExplicitField.eq_zero_of_mul_eq_zero_left hSubNe hSq
    have hEqNeg : u.Eq v.neg := ⟨c, hc, hP, by
      dsimp only [PencilState.neg]
      calc u.eta = (u.eta + c * v.eta) - c * v.eta := by ring1
        _ = 0 - c * v.eta := by rw [hAdd0]
        _ = c * -v.eta := by ring1⟩
    have huη : u.eta ≠ 0 := by
      intro h0; apply hSubNe
      rw [h0] at hAdd0 ⊢
      calc 0 - c * v.eta = -(0 + c * v.eta) := by ring1
        _ = -0 := by rw [hAdd0]
        _ = 0 := by ring1
    exact ⟨⟨c⁻¹, ExplicitField.inv_ne_zero hc,
      by calc v.point.coords = Vec3.scale (c⁻¹ * c) v.point.coords := by
                rw [mul_comm c⁻¹ c, ExplicitField.mul_inv_cancel _ hc, scale_one]
            _ = Vec3.scale c⁻¹ (Vec3.scale c v.point.coords) := (Vec3.scale_scale _ _ _).symm
            _ = Vec3.scale c⁻¹ u.point.coords := by rw [← hP],
      by dsimp only [PencilState.neg]
         apply ExplicitField.eq_of_mul_eq_mul_left hc
         calc c * v.eta = (u.eta + c * v.eta) - u.eta := by ring1
           _ = 0 - u.eta := by rw [hAdd0]
           _ = -(u.eta) := by ring1
           _ = (c * c⁻¹) * (-u.eta) := by rw [ExplicitField.mul_inv_cancel _ hc]; ring1
           _ = c * (c⁻¹ * -u.eta) := by ring1⟩, huη⟩
  -- Now split on point coincidences among s₁, s₂, s₃ (using decidable `P2Point.beq`):
  by_cases hbp12 : s₁.point.beq s₂.point = true
  · have hp12 : s₁.point.Eq s₂.point := (P2Point.beq_eq_true_iff _ _).mp hbp12
    rcases hSamePtNeg hp12 h12 with ⟨h2Neg, hη1⟩
    have hp13 : ¬ s₁.point.Eq s₃.point := by
      intro hp
      rcases hSamePtNeg hp h13 with ⟨h3Neg, _⟩
      exact h23 (h2Neg.trans h3Neg.symm)
    rw [pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₁) h2Neg,
      pencilDiff_congr hTwo C D hSm h2Neg (PencilState.Eq.refl s₃)]
    exact hTanCocycle s₁ s₃ hη1 hp13
  have hp12 : ¬ s₁.point.Eq s₂.point := fun h => hbp12 ((P2Point.beq_eq_true_iff _ _).mpr h)
  by_cases hbp23 : s₂.point.beq s₃.point = true
  · have hp23 : s₂.point.Eq s₃.point := (P2Point.beq_eq_true_iff _ _).mp hbp23
    rcases hSamePtNeg hp23 h23 with ⟨h3Neg, hη2⟩
    have hNe21 : ¬ s₂.point.Eq s₁.point := fun h => hp12 h.symm
    -- Want: d(s₁, s₂) + d(s₂, s₂.neg) = d(s₁, s₂.neg). Take neg of hTanCocycle s₂ s₁!
    rw [pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₂) h3Neg,
      pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₁) h3Neg]
    have hT := hTanCocycle s₂ s₁ hη2 hNe21
    -- hT : d(s₂, s₂.neg) + d(s₂.neg, s₁) = d(s₂, s₁)
    -- So d(s₁, s₂) + d(s₂, s₂.neg) = -(d(s₂, s₁)) + d(s₂, s₂.neg) = -(d(s₂.neg, s₁)) = d(s₁, s₂.neg)!
    have hNeg := congrArg Point.neg hT
    rw [Point.neg_add, ← pencilDiff_antisymm hTwo C D hSm s₂ s₁,
      ← pencilDiff_antisymm hTwo C D hSm s₂.neg s₁] at hNeg
    -- hNeg : -(d(s₂, s₂.neg)) + d(s₁, s₂.neg) = d(s₁, s₂)
    -- Add d(s₂, s₂.neg) on right!
    have hAdd := congrArg (fun P => Point.add P (pencilDiff hTwo C D hSm s₂ s₂.neg)) hNeg
    rw [Point.add_comm (pencilDiff hTwo C D hSm s₂ s₂.neg).neg] at hAdd
    have hCancel : Point.add (Point.add (pencilDiff hTwo C D hSm s₁ s₂.neg)
        (pencilDiff hTwo C D hSm s₂ s₂.neg).neg) (pencilDiff hTwo C D hSm s₂ s₂.neg) =
        pencilDiff hTwo C D hSm s₁ s₂.neg := by
      have h := Point.add_neg_add_cancel hTwo (pencilDiff hTwo C D hSm s₁ s₂.neg)
        (pencilDiff hTwo C D hSm s₂ s₂.neg).neg
      rw [Point.neg_neg] at h; exact h
    rw [hCancel] at hAdd
    exact hAdd.symm
  have hp23 : ¬ s₂.point.Eq s₃.point := fun h => hbp23 ((P2Point.beq_eq_true_iff _ _).mpr h)
  by_cases hbp13 : s₁.point.beq s₃.point = true
  · have hp13 : s₁.point.Eq s₃.point := (P2Point.beq_eq_true_iff _ _).mp hbp13
    rcases hSamePtNeg hp13 h13 with ⟨h3Neg, hη1⟩
    -- Want: d(s₁, s₂) + d(s₂, s₁.neg) = d(s₁, s₁.neg)!
    rw [pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₂) h3Neg,
      pencilDiff_congr hTwo C D hSm (PencilState.Eq.refl s₁) h3Neg]
    have hT := hTanCocycle s₁ s₂ hη1 hp12
    -- hT : d(s₁, s₁.neg) + d(s₁.neg, s₂) = d(s₁, s₂)
    -- Add d(s₂, s₁.neg) = -(d(s₁.neg, s₂)) to both sides!
    have hAdd := congrArg (fun P => Point.add P (pencilDiff hTwo C D hSm s₁.neg s₂).neg) hT
    rw [Point.add_neg_add_cancel hTwo, ← pencilDiff_antisymm hTwo C D hSm s₁.neg s₂] at hAdd
    exact hAdd.symm
  have hp13 : ¬ s₁.point.Eq s₃.point := fun h => hbp13 ((P2Point.beq_eq_true_iff _ _).mpr h)
  -- Generic case: P₁, P₂, P₃ are pairwise distinct! Use 3-point canonical frame!
  rcases frame3_exists hTwo C s₁.onOuter s₂.onOuter s₃.onOuter hp12 hp23 hp13 with
    ⟨M, β, c₁, c₃, hMDet, hβ, hc₁, hc₃, hCong, hM0, hM2, hM111⟩
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
  set e1 := M.det / β ^ 2 * (c₁ * s₁.eta)
  set e2 := M.det / β ^ 2 * (c₃ * s₂.eta)
  set e3 := M.det / β ^ 2 * s₃.eta
  have he1 : e1 ^ 2 = -(B'.det * B'.a00) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨1, 0, 0⟩ (c₁ * s₁.eta) (by
      rw [hM0, Sym3.qform_scale]
      calc (c₁ * s₁.eta) ^ 2 = c₁ ^ 2 * s₁.eta ^ 2 := by ring1
        _ = c₁ ^ 2 * -(D.mat.det * D.mat.qform s₁.point.coords) := by
              rw [s₁.eta_sq]; unfold PonceletFlag.tangentDisc; ring1
        _ = -(D.mat.det * (c₁ ^ 2 * D.mat.qform s₁.point.coords)) := by ring1)
    change e1 ^ 2 = -(B'.det * B'.qform ⟨1, 0, 0⟩) at h
    have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have he2 : e2 ^ 2 = -(B'.det * B'.a22) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨0, 0, 1⟩ (c₃ * s₂.eta) (by
      rw [hM2, Sym3.qform_scale]
      calc (c₃ * s₂.eta) ^ 2 = c₃ ^ 2 * s₂.eta ^ 2 := by ring1
        _ = c₃ ^ 2 * -(D.mat.det * D.mat.qform s₂.point.coords) := by
              rw [s₂.eta_sq]; unfold PonceletFlag.tangentDisc; ring1
        _ = -(D.mat.det * (c₃ ^ 2 * D.mat.qform s₂.point.coords)) := by ring1)
    change e2 ^ 2 = -(B'.det * B'.qform ⟨0, 0, 1⟩) at h
    have hQ : B'.qform ⟨0, 0, 1⟩ = B'.a22 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have he3 : e3 ^ 2 = -(B'.det * (B'.a00 + B'.a11 + B'.a22 + 2 * (B'.a01 + B'.a02 + B'.a12))) := by
    have h := canon_eta_sq C D M β hMDet hβ ⟨1, 1, 1⟩ s₃.eta (by rw [hM111]; exact s₃.eta_sq)
    change e3 ^ 2 = -(B'.det * B'.qform ⟨1, 1, 1⟩) at h
    have hQ : B'.qform ⟨1, 1, 1⟩ = B'.a00 + B'.a11 + B'.a22 + 2 * (B'.a01 + B'.a02 + B'.a12) := by
      unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hQ] at h; exact h
  have hOneNe : (1 : K) ≠ 0 := fun h1 => C.det_ne_zero (by rw [← mul_one C.mat.det, h1, mul_zero])
  have hEvalPair : ∀ (u v : PencilState C D) (Qu Qv : Vec3 K) (cu cv lam' r' : K),
      ¬ u.point.Eq v.point → cu ≠ 0 → cv ≠ 0 →
      M.mulVec Qu = Vec3.scale cu u.point.coords →
      M.mulVec Qv = Vec3.scale cv v.point.coords →
      Vec3.cross Qu Qv ≠ Vec3.zero →
      (stdJPos K).bform Qu Qv = 1 →
      ((M.det / β ^ 2 * (cu * u.eta)) * (M.det / β ^ 2 * (cv * v.eta)) / B'.det - B'.bform Qu Qv) /
        (stdJPos K).bform Qu Qv = lam' →
      Vec3.scale B'.det⁻¹ (Vec3.add
        (Vec3.scale (M.det / β ^ 2 * (cv * v.eta)) ((Sym3.pencil lam' (stdJPos K) B').mulVec Qu))
        (Vec3.scale (M.det / β ^ 2 * (cu * u.eta)) ((Sym3.pencil lam' (stdJPos K) B').mulVec Qv))) =
        Vec3.scale r' (Vec3.cross Qu Qv) →
      ∃ hOn : (pencilA3 C D * r') ^ 2 = (pencilCurve C D hSm).evalCubic (pencilA3 C D * lam'),
        pencilDiff hTwo C D hSm u v = Point.affine (pencilA3 C D * lam') (pencilA3 C D * r') hOn := by
    intro u v Qu Qv cu cv lam' r' huv hcu hcv hMu hMv hQCr hJ1 hLamEq hCanon
    have huvEq : ¬ u.Eq v := fun ⟨c, hc, hP, _⟩ => huv ⟨c, hc, hP⟩
    have hCrNe : Vec3.cross u.point.coords v.point.coords ≠ Vec3.zero := fun hZ =>
      huv ((projEq_iff_cross_eq_zero u.point.nonzero v.point.nonzero).mpr hZ)
    have hSc := chord_scale_inv C D hcu hcv hCrNe (bform_ne_zero_of_ne C u.onOuter v.onOuter huv)
      (pencilDiff_chord_props hTwo C D hSm u v huv).1
    have hInv := chord_congruence_inv C D M β hMDet hβ hCong Qu Qv (cu * u.eta) (cv * v.eta)
      hQCr (by rw [hJ1]; exact hOneNe) r' (by rw [hLamEq]; exact hCanon)
    rw [hMu, hMv, hLamEq] at hInv
    have hL : chordLam C D u.point.coords u.eta v.point.coords v.eta = lam' := by
      rw [← hSc.1, hInv.1]
    have hR : chordRatio C D u.point.coords u.eta v.point.coords v.eta = r' := by
      rw [← hSc.2, hInv.2.2]
    have hOn : (pencilA3 C D * r') ^ 2 = (pencilCurve C D hSm).evalCubic (pencilA3 C D * lam') := by
      rw [← hL, ← hR]; exact (pencilDiff_chord_props hTwo C D hSm u v huv).2
    refine ⟨hOn, ?_⟩
    unfold pencilDiff
    rw [dite_eq_right (fun h => huvEq ((PencilState.beq_eq_true_iff _ _).mp h)),
      dite_eq_right (fun h => huv ((P2Point.beq_eq_true_iff _ _).mp h))]
    exact Point.affine_ext (by rw [hL]) (by rw [hR])
  -- Evaluate all three differences in the 3-point frame:
  have hQ12 : Vec3.cross (⟨1, 0, 0⟩ : Vec3 K) ⟨0, 0, 1⟩ ≠ Vec3.zero := by
    intro h0; have hr := congrArg Vec3.r h0; unfold Vec3.cross Vec3.zero at hr; dsimp only at hr
    exact C.det_ne_zero (by
      calc C.mat.det = -(C.mat.det * (0 * 0 - 1 * 1)) := by ring1
        _ = -(C.mat.det * 0) := by rw [hr]
        _ = 0 := by ring1)
  have hQ23 : Vec3.cross (⟨0, 0, 1⟩ : Vec3 K) ⟨1, 1, 1⟩ ≠ Vec3.zero := by
    intro h0; have hr := congrArg Vec3.r h0; unfold Vec3.cross Vec3.zero at hr; dsimp only at hr
    exact C.det_ne_zero (by
      calc C.mat.det = C.mat.det * (1 * 1 - 1 * 0) := by ring1
        _ = C.mat.det * 0 := by rw [hr]
        _ = 0 := by ring1)
  have hQ13 : Vec3.cross (⟨1, 0, 0⟩ : Vec3 K) ⟨1, 1, 1⟩ ≠ Vec3.zero := by
    intro h0; have hs := congrArg Vec3.s h0; unfold Vec3.cross Vec3.zero at hs; dsimp only at hs
    exact C.det_ne_zero (by
      calc C.mat.det = C.mat.det * (1 * 1 - 1 * 0) := by ring1
        _ = C.mat.det * 0 := by rw [hs]
        _ = 0 := by ring1)
  have hJ12 : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = 1 := by
    unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hJ23 : (stdJPos K).bform ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ = 1 := by
    unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hJ13 : (stdJPos K).bform ⟨1, 0, 0⟩ ⟨1, 1, 1⟩ = 1 := by
    unfold stdJPos Sym3.bform Sym3.mulVec Vec3.dot; ring1
  have hLam12 : (e1 * e2 / B'.det - B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) /
      (stdJPos K).bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = e1 * e2 / B'.det - B'.a02 := by
    rw [hJ12]
    have hB : B'.bform ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = B'.a02 := by unfold Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hB]; apply ExplicitField.eq_of_mul_eq_mul_right hOneNe
    rw [ExplicitField.div_mul_cancel _ hOneNe, mul_one]
  rcases hEvalPair s₁ s₂ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ c₁ c₃ (e1 * e2 / B'.det - B'.a02)
      (-(e2 * B'.a01 + e1 * B'.a12) / B'.det) hp12 hc₁ hc₃ hM0 hM2 hQ12 hJ12 hLam12
      (by rw [← hLam12]; exact canon_rhs_12 B' e1 e2 hB'Det he1 he2) with ⟨hOn12, hEq12⟩
  rcases canon_rhs_23 B' e2 e3 hB'Det he2 he3 with ⟨hLam23, hRhs23⟩
  rcases hEvalPair s₂ s₃ ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ c₃ 1
      (e2 * e3 / B'.det - (B'.a02 + B'.a12 + B'.a22))
      ((e2 * (B'.a01 + 2 * B'.a02 + B'.a11 + 3 * B'.a12 + 2 * B'.a22) +
        e3 * (B'.a12 + 2 * B'.a22)) / B'.det)
      hp23 hc₃ hOneNe hM2 (by rw [scale_one]; exact hM111) hQ23 hJ23
      (by rw [one_mul]; exact hLam23) (by rw [one_mul, ← hLam23]; exact hRhs23) with ⟨hOn23, hEq23⟩
  rcases canon_rhs_13 B' e1 e3 hB'Det he1 he3 with ⟨hLam13, hRhs13⟩
  rcases hEvalPair s₁ s₃ ⟨1, 0, 0⟩ ⟨1, 1, 1⟩ c₁ 1
      (e1 * e3 / B'.det - (B'.a00 + B'.a01 + B'.a02))
      (-(e1 * (2 * B'.a00 + 3 * B'.a01 + 2 * B'.a02 + B'.a11 + B'.a12) +
        e3 * (2 * B'.a00 + B'.a01)) / B'.det)
      hp13 hc₁ hOneNe hM0 (by rw [scale_one]; exact hM111) hQ13 hJ13
      (by rw [one_mul]; exact hLam13) (by rw [one_mul, ← hLam13]; exact hRhs13) with ⟨hOn13, hEq13⟩
  rw [hEq12, hEq23, hEq13]
  have ha3D : pencilA3 C D * B'.det = 2 := by
    rw [← ha3, ExplicitField.div_mul_cancel _ hB'Det]; unfold pencilDelta3 stdJPos Sym3.det; ring1
  apply canon_cocycle_distinct hTwo B'.a00 B'.a01 B'.a02 B'.a11 B'.a12 B'.a22 e1 e2 e3
    hB'Det he1 he2 he3 (pencilCurve C D hSm) ha2.symm
    (by unfold pencilCurve; dsimp only; rw [ha1, ha3])
    (by unfold pencilCurve; dsimp only; rw [ha3])
  · calc pencilA3 C D * (e1 * e2 / B'.det - B'.a02) * B'.det ^ 2
        = (pencilA3 C D * B'.det) * (e1 * e2 / B'.det * B'.det - B'.a02 * B'.det) := by ring1
      _ = 2 * (e1 * e2 - B'.a02 * B'.det) := by rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]
  · calc pencilA3 C D * (-(e2 * B'.a01 + e1 * B'.a12) / B'.det) * B'.det ^ 2
        = (pencilA3 C D * B'.det) * (-(e2 * B'.a01 + e1 * B'.a12) / B'.det * B'.det) := by ring1
      _ = -2 * (e2 * B'.a01 + e1 * B'.a12) := by rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]; ring1
  · calc pencilA3 C D * (e2 * e3 / B'.det - (B'.a02 + B'.a12 + B'.a22)) * B'.det ^ 2
        = (pencilA3 C D * B'.det) *
            (e2 * e3 / B'.det * B'.det - (B'.a02 + B'.a12 + B'.a22) * B'.det) := by ring1
      _ = 2 * (e2 * e3 - (B'.a02 + B'.a12 + B'.a22) * B'.det) := by
            rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]
  · calc pencilA3 C D * ((e2 * (B'.a01 + 2 * B'.a02 + B'.a11 + 3 * B'.a12 + 2 * B'.a22) +
          e3 * (B'.a12 + 2 * B'.a22)) / B'.det) * B'.det ^ 2
        = (pencilA3 C D * B'.det) * ((e2 * (B'.a01 + 2 * B'.a02 + B'.a11 + 3 * B'.a12 + 2 * B'.a22) +
            e3 * (B'.a12 + 2 * B'.a22)) / B'.det * B'.det) := by ring1
      _ = 2 * (e2 * (B'.a01 + 2 * B'.a02 + B'.a11 + 3 * B'.a12 + 2 * B'.a22) +
            e3 * (B'.a12 + 2 * B'.a22)) := by rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]
  · calc pencilA3 C D * (e1 * e3 / B'.det - (B'.a00 + B'.a01 + B'.a02)) * B'.det ^ 2
        = (pencilA3 C D * B'.det) *
            (e1 * e3 / B'.det * B'.det - (B'.a00 + B'.a01 + B'.a02) * B'.det) := by ring1
      _ = 2 * (e1 * e3 - (B'.a00 + B'.a01 + B'.a02) * B'.det) := by
            rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]
  · calc pencilA3 C D * (-(e1 * (2 * B'.a00 + 3 * B'.a01 + 2 * B'.a02 + B'.a11 + B'.a12) +
          e3 * (2 * B'.a00 + B'.a01)) / B'.det) * B'.det ^ 2
        = (pencilA3 C D * B'.det) *
            (-(e1 * (2 * B'.a00 + 3 * B'.a01 + 2 * B'.a02 + B'.a11 + B'.a12) +
              e3 * (2 * B'.a00 + B'.a01)) / B'.det * B'.det) := by ring1
      _ = -2 * (e1 * (2 * B'.a00 + 3 * B'.a01 + 2 * B'.a02 + B'.a11 + B'.a12) +
            e3 * (2 * B'.a00 + B'.a01)) := by
              rw [ha3D, ExplicitField.div_mul_cancel _ hB'Det]; ring1

/-! ## Orientation-exact tangent step `pencilStep`, Commutativity, and General Pencil Closure -/

/-- Orientation-exact tangent line from a point `P` to a smooth conic `D` with signed root `s`
(`s² = tangentDisc D P`): produces an explicit line `ℓ` through `P` tangent to `D` satisfying
`P × (D.mat.adj ℓ) = s • ℓ` with zero sign ambiguity across all branches (including `s = 0`). -/
@[expose] def orientedTangentLine [DecidableEq K] (D : SmoothConic K)
    (P : P2Point K) (s : K) (_hs : s ^ 2 = PonceletFlag.tangentDisc D P) : P2Line K :=
  let basis := PonceletFlag.perpBasis P
  let L1 := basis.1
  let L2 := basis.2.1
  let c := basis.2.2
  let q11 := D.mat.adj.qform L1
  let q12 := D.mat.adj.bform L1 L2
  let q22 := D.mat.adj.qform L2
  have hCross := PonceletFlag.perpBasis_cross P
  have hCrossNe : Vec3.cross L1 L2 ≠ Vec3.zero := by
    rw [hCross.1]; exact scale_ne_zero hCross.2 P.nonzero
  if hq11 : q11 ≠ 0 then
    let ℓv := Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)
    ⟨ℓv, by
      intro h0
      have hC : Vec3.cross L1 ℓv = Vec3.scale q11 (Vec3.cross L1 L2) := by
        unfold ℓv Vec3.cross Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [h0] at hC
      have hZ : Vec3.cross L1 Vec3.zero = Vec3.zero := by
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hZ] at hC
      exact scale_ne_zero hq11 hCrossNe hC.symm⟩
  else if hq22 : q22 ≠ 0 then
    let ℓv := Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)
    ⟨ℓv, by
      intro h0
      have hC : Vec3.cross ℓv L2 = Vec3.scale q22 (Vec3.cross L1 L2) := by
        unfold ℓv Vec3.cross Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [h0] at hC
      have hZ : Vec3.cross Vec3.zero L2 = Vec3.zero := by
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hZ] at hC
      exact scale_ne_zero hq22 hCrossNe hC.symm⟩
  else if hq12 : q12 + c * s = 0 then
    ⟨L1, fun h0 => hCrossNe (by
      rw [h0]; unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1))⟩
  else
    ⟨L2, fun h0 => hCrossNe (by
      rw [h0]; unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1))⟩

/-- `orientedTangentLine` passes through `P`, is tangent to `D`, and satisfies the exact signed
eigen-cross law `P × (D.mat.adj ℓ) = s • ℓ`. -/
theorem orientedTangentLine_props [DecidableEq K] (D : SmoothConic K)
    (P : P2Point K) (s : K) (hs : s ^ 2 = PonceletFlag.tangentDisc D P) :
    let ℓ := orientedTangentLine D P s hs
    Incident P ℓ ∧ D.isTangent ℓ ∧
      Vec3.cross P.coords (D.mat.adj.mulVec ℓ.coords) = Vec3.scale s ℓ.coords := by
  intro ℓ
  set basis := PonceletFlag.perpBasis P
  set L1 := basis.1
  set L2 := basis.2.1
  set c := basis.2.2
  set q11 := D.mat.adj.qform L1
  set q12 := D.mat.adj.bform L1 L2
  set q22 := D.mat.adj.qform L2
  have hCross := PonceletFlag.perpBasis_cross P
  have hDisc : q12 ^ 2 - q11 * q22 = (c * s) ^ 2 := by
    have hComp := Sym3.qform_adj_cross D.mat.adj L1 L2
    rw [Sym3.adj_adj, hCross.1] at hComp
    have hSc : (Sym3.scale D.mat.det D.mat).qform (Vec3.scale c P.coords) =
        D.mat.det * c ^ 2 * D.mat.qform P.coords := by
      unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Vec3.scale Sym3.mulVec; ring1
    rw [hSc] at hComp
    unfold PonceletFlag.tangentDisc at hs
    calc q12 ^ 2 - q11 * q22 = -(q11 * q22 - q12 ^ 2) := by ring1
      _ = -(D.mat.det * c ^ 2 * D.mat.qform P.coords) := by rw [← hComp]
      _ = c ^ 2 * -(D.mat.det * D.mat.qform P.coords) := by ring1
      _ = c ^ 2 * s ^ 2 := by rw [← hs]
      _ = (c * s) ^ 2 := by ring1
  have hCrossComb : ∀ (α β : K),
      Vec3.scale c (Vec3.cross P.coords
        (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2)))) =
      Vec3.add (Vec3.scale (-(α * q12 + β * q22)) L1)
        (Vec3.scale (α * q11 + β * q12) L2) := by
    intro α β
    rw [← cross_scale_left, ← hCross.1]
    have hBac : ∀ v : Vec3 K, Vec3.cross (Vec3.cross L1 L2) v =
        Vec3.add (Vec3.scale (-(Vec3.dot L2 v)) L1) (Vec3.scale (Vec3.dot L1 v) L2) := by
      intro v; unfold Vec3.cross Vec3.add Vec3.scale Vec3.dot
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hBac]
    have hD1 : Vec3.dot L1 (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2))) =
        α * q11 + β * q12 := by
      unfold q11 q12 Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot Vec3.add Vec3.scale; ring1
    have hD2 : Vec3.dot L2 (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2))) =
        α * q12 + β * q22 := by
      unfold q12 q22 Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot Vec3.add Vec3.scale; ring1
    rw [hD1, hD2]
  have hCancelC : ∀ (u v : Vec3 K), Vec3.scale c u = Vec3.scale c v → u = v := by
    intro u v hEq
    have h := congrArg (Vec3.scale c⁻¹) hEq
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm c⁻¹ c,
      ExplicitField.mul_inv_cancel _ hCross.2, scale_one, scale_one] at h
    exact h
  dsimp only [ℓ]; unfold orientedTangentLine
  by_cases hq11 : q11 ≠ 0
  · rw [dite_eq_left hq11]
    refine ⟨?_, ?_, ?_⟩
    · unfold Incident; dsimp only
      have hD : Vec3.dot P.coords (Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)) =
          (c * s - q12) * Vec3.dot P.coords L1 + q11 * Vec3.dot P.coords L2 := by
        unfold Vec3.dot Vec3.add Vec3.scale; ring1
      rw [hD, PonceletFlag.perpBasis_dot1 P, PonceletFlag.perpBasis_dot2 P]; ring1
    · change D.mat.adj.qform (Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)) = 0
      rw [Sym3.qform_linear_comb]
      change (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22 = 0
      calc (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22
          = q11 * ((c * s) ^ 2 - (q12 ^ 2 - q11 * q22)) := by ring1
        _ = q11 * ((c * s) ^ 2 - (c * s) ^ 2) := by rw [hDisc]
        _ = 0 := by ring1
    · apply hCancelC; dsimp only; rw [hCrossComb]
      have h1 : -((c * s - q12) * q12 + q11 * q22) = c * (s * (c * s - q12)) := by
        calc -((c * s - q12) * q12 + q11 * q22) = (q12 ^ 2 - q11 * q22) - c * s * q12 := by ring1
          _ = (c * s) ^ 2 - c * s * q12 := by rw [hDisc]
          _ = c * (s * (c * s - q12)) := by ring1
      have h2 : (c * s - q12) * q11 + q11 * q12 = c * (s * q11) := by ring1
      rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  · rw [dite_eq_right hq11]
    have hq11Z : q11 = 0 := by by_cases h : q11 = 0; exact h; exact False.elim (hq11 h)
    by_cases hq22 : q22 ≠ 0
    · rw [dite_eq_left hq22]
      refine ⟨?_, ?_, ?_⟩
      · unfold Incident; dsimp only
        have hD : Vec3.dot P.coords (Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)) =
            q22 * Vec3.dot P.coords L1 + -(q12 + c * s) * Vec3.dot P.coords L2 := by
          unfold Vec3.dot Vec3.add Vec3.scale; ring1
        rw [hD, PonceletFlag.perpBasis_dot1 P, PonceletFlag.perpBasis_dot2 P]; ring1
      · change D.mat.adj.qform (Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)) = 0
        rw [Sym3.qform_linear_comb]
        change q22 ^ 2 * q11 + 2 * q22 * -(q12 + c * s) * q12 + (-(q12 + c * s)) ^ 2 * q22 = 0
        calc q22 ^ 2 * q11 + 2 * q22 * -(q12 + c * s) * q12 + (-(q12 + c * s)) ^ 2 * q22
            = q22 * ((c * s) ^ 2 - (q12 ^ 2 - q11 * q22)) := by ring1
          _ = q22 * ((c * s) ^ 2 - (c * s) ^ 2) := by rw [hDisc]
          _ = 0 := by ring1
      · apply hCancelC; dsimp only; rw [hCrossComb]
        have h1 : -(q22 * q12 + -(q12 + c * s) * q22) = c * (s * q22) := by ring1
        have h2 : q22 * q11 + -(q12 + c * s) * q12 = c * (s * -(q12 + c * s)) := by
          calc q22 * q11 + -(q12 + c * s) * q12 = -(q12 ^ 2 - q11 * q22) - c * s * q12 := by ring1
            _ = -(c * s) ^ 2 - c * s * q12 := by rw [hDisc]
            _ = c * (s * -(q12 + c * s)) := by ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    · rw [dite_eq_right hq22]
      have hq22Z : q22 = 0 := by by_cases h : q22 = 0; exact h; exact False.elim (hq22 h)
      by_cases hq12 : q12 + c * s = 0
      · rw [dite_eq_left hq12]
        refine ⟨PonceletFlag.perpBasis_dot1 P, hq11Z, ?_⟩
        apply hCancelC; dsimp only
        have hL1Comb : L1 = Vec3.add (Vec3.scale 1 L1) (Vec3.scale 0 L2) := by
          unfold Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        change Vec3.scale c (Vec3.cross P.coords (D.mat.adj.mulVec L1)) = Vec3.scale c (Vec3.scale s L1)
        conv_lhs => rw [hL1Comb]
        rw [hCrossComb]
        have h1 : -(1 * q12 + 0 * q22) = c * s := by
          calc -(1 * q12 + 0 * q22) = c * s - (q12 + c * s) := by ring1
            _ = c * s - 0 := by rw [hq12]
            _ = c * s := by ring1
        have h2 : 1 * q11 + 0 * q12 = 0 := by rw [hq11Z]; ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      · rw [dite_eq_right hq12]
        have hq12Eq : q12 = c * s := by
          have hFac : (q12 - c * s) * (q12 + c * s) = 0 := by
            calc (q12 - c * s) * (q12 + c * s) = (q12 ^ 2 - q11 * q22) - (c * s) ^ 2 + q11 * q22 := by ring1
              _ = (c * s) ^ 2 - (c * s) ^ 2 + 0 * 0 := by rw [hDisc, hq11Z, hq22Z]
              _ = 0 := by ring1
          have hSub := ExplicitField.eq_zero_of_mul_eq_zero_right hq12 hFac
          calc q12 = (q12 - c * s) + c * s := by ring1
            _ = 0 + c * s := by rw [hSub]
            _ = c * s := by ring1
        refine ⟨PonceletFlag.perpBasis_dot2 P, hq22Z, ?_⟩
        apply hCancelC; dsimp only
        have hL2Comb : L2 = Vec3.add (Vec3.scale 0 L1) (Vec3.scale 1 L2) := by
          unfold Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        change Vec3.scale c (Vec3.cross P.coords (D.mat.adj.mulVec L2)) = Vec3.scale c (Vec3.scale s L2)
        conv_lhs => rw [hL2Comb]
        rw [hCrossComb]
        have h1 : -(0 * q12 + 1 * q22) = 0 := by rw [hq22Z]; ring1
        have h2 : 0 * q11 + 1 * q12 = c * s := by rw [hq12Eq]; ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Tangent-discriminant scaling for an oriented pencil conic `op`:
`tangentDisc op.conic P = (op.ratio)² * tangentDisc D P` for any `P ∈ C`. -/
private theorem orientedConic_tangentDisc {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) {P : P2Point K} (hOn : C.contains P) :
    PonceletFlag.tangentDisc op.conic P = op.ratio ^ 2 * PonceletFlag.tangentDisc D P := by
  unfold PonceletFlag.tangentDisc OrientedPencilConic.conic
  dsimp only
  rw [op.det_eq]
  have hQ : (Sym3.pencil op.lam C.mat D.mat).qform P.coords = D.mat.qform P.coords := by
    have hLin : (Sym3.pencil op.lam C.mat D.mat).qform P.coords =
        op.lam * C.mat.qform P.coords + D.mat.qform P.coords := by
      unfold Sym3.pencil Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hLin, hOn]; ring1
  rw [hQ]; ring1

/-- One Poncelet pencil step `T_{P_λ} : PencilState C D → PencilState C D` associated to an
oriented smooth conic `op` in the smooth pencil `(C, D)`: draws the oriented tangent line `ℓ` from
`s.point` to `op.conic`, takes the second intersection `P'` of `ℓ` with `C`, and extracts the
negated outgoing orientation `η'` on `D`. -/
@[expose] def pencilStep [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) : PencilState C D :=
  have hSq1 : (op.ratio * s.eta) ^ 2 = PonceletFlag.tangentDisc op.conic s.point := by
    rw [orientedConic_tangentDisc op s.onOuter, ← s.eta_sq]; ring1
  let ℓ := orientedTangentLine op.conic s.point (op.ratio * s.eta) hSq1
  have hProps := orientedTangentLine_props op.conic s.point (op.ratio * s.eta) hSq1
  let P' := otherPoint hTwo C s.point ℓ s.onOuter hProps.1
  have hP'On := otherPoint_contains hTwo C s.point ℓ s.onOuter hProps.1
  have hP'Inc := otherPoint_incident hTwo C s.point ℓ s.onOuter hProps.1
  let μ' := vecRatio (Vec3.cross P'.coords (op.conic.mat.adj.mulVec ℓ.coords)) ℓ.coords
  { point := P'
    eta := -μ' / op.ratio
    onOuter := hP'On
    eta_sq := by
      have hCr := (cross_adj_mulVec_prop op.conic.mat P'.coords ℓ.coords P'.nonzero ℓ.nonzero
        hP'Inc hProps.2.1).2
      have hTd := orientedConic_tangentDisc op hP'On
      unfold PonceletFlag.tangentDisc at hTd
      have hR2 : op.ratio ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero op.ratio_ne_zero
      apply ExplicitField.eq_of_mul_eq_mul_right hR2
      calc (-μ' / op.ratio) ^ 2 * op.ratio ^ 2 = (-μ' / op.ratio * op.ratio) ^ 2 := by ring1
        _ = (-μ') ^ 2 := by rw [ExplicitField.div_mul_cancel _ op.ratio_ne_zero]
        _ = μ' ^ 2 := by ring1
        _ = -(op.conic.mat.det * op.conic.mat.qform P'.coords) := hCr
        _ = op.ratio ^ 2 * PonceletFlag.tangentDisc D P' := hTd
        _ = PonceletFlag.tangentDisc D P' * op.ratio ^ 2 := by ring1 }

/-- Smoothness forbids `B P ∝ A P` at any `P ∈ C ∩ D`: otherwise `C` and `D` are tangent at `P`
and the pencil cubic has a double root (`cubicDisc = 0`). -/
private theorem not_collinear_mulVec_of_pencilSmooth [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) {P : P2Point K}
    (hOnC : C.contains P) (_hOnD : D.contains P)
    (hCol : ∃ k : K, D.mat.mulVec P.coords = Vec3.scale k (C.mat.mulVec P.coords)) : False := by
  rcases exists_distinct_point_on_conic hTwo C P hOnC with ⟨P₂, hP₂On, hNe⟩
  rcases frame2_exists hTwo C hOnC hP₂On hNe with ⟨M, β, _, hMDet, hβ, _, hCong, hM0, _⟩
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
  rcases hCol with ⟨k, hk⟩
  have hB'Col : B'.mulVec ⟨1, 0, 0⟩ = Vec3.scale k ⟨0, 0, 1⟩ := by
    have h1 := Sym3.congruence_mulVec M D.mat ⟨1, 0, 0⟩
    rw [hM0, hk, Mat3.mulVec_scale] at h1
    have h2 := Sym3.congruence_mulVec M C.mat ⟨1, 0, 0⟩
    rw [hM0, hCong] at h2
    have hStd : (Sym3.scale β (stdJPos K)).mulVec ⟨1, 0, 0⟩ = Vec3.scale β ⟨0, 0, 1⟩ := by
      unfold Sym3.scale stdJPos Sym3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hStd] at h2
    have hSc : B'.mulVec ⟨1, 0, 0⟩ = Vec3.scale β⁻¹ ((Sym3.congruence M D.mat).mulVec ⟨1, 0, 0⟩) := by
      dsimp only [B']; unfold Sym3.scale Sym3.mulVec Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hSc, h1, ← h2, Vec3.scale_scale, Vec3.scale_scale]
    have hβInv : β⁻¹ * β = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hβ
    congr 1; calc β⁻¹ * k * β = k * (β⁻¹ * β) := by ring1
      _ = k * 1 := by rw [hβInv]
      _ = k := by ring1
  have hb00 : B'.a00 = 0 := by
    have ht := congrArg Vec3.t hB'Col; unfold Sym3.mulVec Vec3.scale at ht; dsimp only at ht
    calc B'.a00 = B'.a00 * 1 + B'.a01 * 0 + B'.a02 * 0 := by ring1
      _ = k * 0 := ht
      _ = 0 := by ring1
  have hb01 : B'.a01 = 0 := by
    have hr := congrArg Vec3.r hB'Col; unfold Sym3.mulVec Vec3.scale at hr; dsimp only at hr
    calc B'.a01 = B'.a01 * 1 + B'.a11 * 0 + B'.a12 * 0 := by ring1
      _ = k * 0 := hr
      _ = 0 := by ring1
  have hB'Eq : B' = ⟨⟨0, B'.a11, B'.a22⟩, ⟨0, B'.a02, B'.a12⟩⟩ :=
    Sym3.ext hb00 hb01 rfl rfl rfl rfl
  apply hSm
  rw [← ha1, ← ha2, ← ha3]
  change cubicDisc (pencilDelta2 (stdJPos K) B' / B'.det)
    (pencilDelta1 (stdJPos K) B' / B'.det * (pencilDelta3 (stdJPos K) B' / B'.det))
    ((pencilDelta3 (stdJPos K) B' / B'.det) ^ 2) = 0
  rw [hB'Eq]
  exact canon_disc_zero_of_b00_b01_zero B'.a02 B'.a11 B'.a12 B'.a22 (by rw [← hB'Eq]; exact hB'Det)

/-- **Fundamental Translation Law for General Pencil Steps**:
every oriented pencil conic `op` acts as exact translation by `op.toPoint` on `pencilCurve C D hSm`:
`pencilDiff hTwo C D hSm s (pencilStep hTwo op s) = op.toPoint`. -/
theorem pencilDiff_pencilStep [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) :
    pencilDiff hTwo C D hSm s (pencilStep hTwo op s) = op.toPoint := by
  have hSq1 : (op.ratio * s.eta) ^ 2 = PonceletFlag.tangentDisc op.conic s.point := by
    rw [orientedConic_tangentDisc op s.onOuter, ← s.eta_sq]; ring1
  set ℓ := orientedTangentLine op.conic s.point (op.ratio * s.eta) hSq1
  have hProps := orientedTangentLine_props op.conic s.point (op.ratio * s.eta) hSq1
  set s' := pencilStep hTwo op s
  set P₁ := s.point
  set P₂ := s'.point
  set Dlam := op.conic.mat
  set μ₁ := op.ratio * s.eta
  set μ₂ := vecRatio (Vec3.cross P₂.coords (Dlam.adj.mulVec ℓ.coords)) ℓ.coords
  have hCr1 : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale μ₁ ℓ.coords := hProps.2.2
  have hP₂Inc : Incident P₂ ℓ := otherPoint_incident hTwo C P₁ ℓ s.onOuter hProps.1
  have hCr2 : Vec3.cross P₂.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale μ₂ ℓ.coords :=
    (cross_adj_mulVec_prop Dlam P₂.coords ℓ.coords P₂.nonzero ℓ.nonzero hP₂Inc hProps.2.1).1
  have hη₂ : s'.eta = -μ₂ / op.ratio := rfl
  have hμ₂Eq : μ₂ = -(op.ratio * s'.eta) := by
    rw [hη₂]
    calc μ₂ = -(-μ₂ / op.ratio * op.ratio) := by rw [ExplicitField.div_mul_cancel _ op.ratio_ne_zero]; ring1
      _ = -(op.ratio * (-μ₂ / op.ratio)) := by ring1
  -- Case split on whether P₂ ≃ₚ P₁ (tangent to C) or ¬ P₂ ≃ₚ P₁ (secant chord of C):
  by_cases hbPt : P₁.beq P₂ = true
  · -- Tangent case: ℓ is tangent to C at P₁, so ℓ ∝ C.mat P₁!
    have hPt : P₁.Eq P₂ := (P2Point.beq_eq_true_iff _ _).mp hbPt
    have hCTan : C.isTangent ℓ := (otherPoint_fixed_iff hTwo C P₁ ℓ s.onOuter hProps.1).mp hPt.symm
    have hPropC := cross_adj_mulVec_prop C.mat P₁.coords ℓ.coords P₁.nonzero ℓ.nonzero hProps.1 hCTan
    have hRatC0 : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords = 0 := by
      have h0 : (vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords) ^ 2 = 0 := by
        rw [hPropC.2, s.onOuter]; ring1
      by_cases h : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords = 0
      · exact h
      · exact False.elim (ExplicitField.square_nonzero_of_nonzero h h0)
    have hCrC0 : Vec3.cross (C.mat.adj.mulVec ℓ.coords) P₁.coords = Vec3.zero := by
      have h1 : Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords) = Vec3.zero := by
        rw [hPropC.1, hRatC0, scale_zero]
      have hAnti : Vec3.cross (C.mat.adj.mulVec ℓ.coords) P₁.coords =
          Vec3.scale (-1) (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) := by
        unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hAnti, h1]; unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rcases exists_scale_of_cross_eq_zero P₁.nonzero hCrC0 with ⟨k0, hk0⟩
    have hℓParAP : ∃ k : K, k ≠ 0 ∧ ℓ.coords = Vec3.scale k (C.mat.mulVec P₁.coords) := by
      have hMul := congrArg C.mat.mulVec hk0
      rw [Sym3.mulVec_adj_mulVec, Sym3.mulVec_scale] at hMul
      have hEq : ℓ.coords = Vec3.scale (C.mat.det⁻¹ * k0) (C.mat.mulVec P₁.coords) := by
        have h := congrArg (Vec3.scale C.mat.det⁻¹) hMul
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm C.mat.det⁻¹ C.mat.det,
          ExplicitField.mul_inv_cancel _ C.det_ne_zero, scale_one] at h
        exact h
      have hkNe : C.mat.det⁻¹ * k0 ≠ 0 := by
        intro h0; apply ℓ.nonzero; rw [hEq, h0, scale_zero]
      exact ⟨C.mat.det⁻¹ * k0, hkNe, hEq⟩
    rcases hℓParAP with ⟨k, hk, hℓEq⟩
    -- Prove s.eta ≠ 0 (otherwise P₁ ∈ C ∩ D and D.mat P₁ ∝ C.mat P₁, contradicting PencilSmooth!):
    have hη1Ne : s.eta ≠ 0 := by
      intro h0
      have hOnD : D.contains P₁ := by
        have h := s.eta_sq; rw [h0, PonceletFlag.tangentDisc] at h
        have hMul0 : D.mat.det * D.mat.qform P₁.coords = 0 := by
          calc D.mat.det * D.mat.qform P₁.coords = -(-(D.mat.det * D.mat.qform P₁.coords)) := by ring1
            _ = -(0 ^ 2) := by rw [← h]
            _ = 0 := by ring1
        exact ExplicitField.eq_zero_of_mul_eq_zero_left D.det_ne_zero hMul0
      have hCr1Z : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.zero := by
        rw [hCr1]; dsimp only [μ₁]; rw [h0, mul_zero, scale_zero]
      have hCr1Z' : Vec3.cross (Dlam.adj.mulVec ℓ.coords) P₁.coords = Vec3.zero := by
        have hAnti : Vec3.cross (Dlam.adj.mulVec ℓ.coords) P₁.coords =
            Vec3.scale (-1) (Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords)) := by
          unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        rw [hAnti, hCr1Z]; unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rcases exists_scale_of_cross_eq_zero P₁.nonzero hCr1Z' with ⟨m0, hm0⟩
      have hMul := congrArg Dlam.mulVec hm0
      rw [Sym3.mulVec_adj_mulVec, Sym3.mulVec_scale] at hMul
      have hDlamP : Dlam.mulVec P₁.coords =
          Vec3.add (Vec3.scale op.lam (C.mat.mulVec P₁.coords)) (D.mat.mulVec P₁.coords) := by
        unfold Dlam OrientedPencilConic.conic Sym3.pencil Sym3.mulVec Vec3.add Vec3.scale
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hm0Ne : m0 ≠ 0 := by
        intro h0m; rw [h0m, scale_zero] at hMul
        exact scale_ne_zero op.conic.det_ne_zero ℓ.nonzero hMul
      have hCol : D.mat.mulVec P₁.coords =
          Vec3.scale (m0⁻¹ * (Dlam.det * k) - op.lam) (C.mat.mulVec P₁.coords) := by
        rw [hℓEq, Vec3.scale_scale] at hMul
        have h1 := congrArg (Vec3.scale m0⁻¹) hMul
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm m0⁻¹ m0,
          ExplicitField.mul_inv_cancel _ hm0Ne, scale_one, hDlamP] at h1
        have hSub : ∀ a b : K, ∀ u v : Vec3 K, Vec3.add (Vec3.scale a v) u = Vec3.scale b v →
            u = Vec3.scale (b - a) v := by
          intro a b u v hE
          have ht := congrArg Vec3.t hE; have hr := congrArg Vec3.r hE; have hs := congrArg Vec3.s hE
          unfold Vec3.add Vec3.scale at ht hr hs
          dsimp only at ht hr hs
          unfold Vec3.scale
          exact Vec3.ext
            (by calc u.t = (a * v.t + u.t) - a * v.t := by ring1
                  _ = b * v.t - a * v.t := by rw [ht]
                  _ = (b - a) * v.t := by ring1)
            (by calc u.r = (a * v.r + u.r) - a * v.r := by ring1
                  _ = b * v.r - a * v.r := by rw [hr]
                  _ = (b - a) * v.r := by ring1)
            (by calc u.s = (a * v.s + u.s) - a * v.s := by ring1
                  _ = b * v.s - a * v.s := by rw [hs]
                  _ = (b - a) * v.s := by ring1)
        exact hSub op.lam (m0⁻¹ * (Dlam.det * k)) (D.mat.mulVec P₁.coords) (C.mat.mulVec P₁.coords) h1.symm
      exact not_collinear_mulVec_of_pencilSmooth hTwo hSm s.onOuter hOnD ⟨_, hCol⟩
    -- Prove ¬ s.Eq s' (because P₂ = c P₁ implies μ₂ = c μ₁, hence s'.eta = -c * s.eta ≠ c * s.eta):
    have hNotEq : ¬ s.Eq s' := by
      rintro ⟨c, hc, hPEq, hEEq⟩
      have hCrSc : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale (c * μ₂) ℓ.coords := by
        rw [hPEq, cross_scale_left, hCr2, Vec3.scale_scale]
      have hμEq : μ₁ = c * μ₂ := eq_of_scale_eq ℓ.nonzero (hCr1.symm.trans hCrSc)
      rw [hμ₂Eq] at hμEq
      have h2 : 2 * (op.ratio * s.eta) = 0 := by
        dsimp only [μ₁] at hμEq
        calc 2 * (op.ratio * s.eta) = op.ratio * s.eta + op.ratio * (c * s'.eta) := by rw [← hEEq]; ring1
          _ = op.ratio * s.eta - c * -(op.ratio * s'.eta) := by ring1
          _ = op.ratio * s.eta - op.ratio * s.eta := by rw [← hμEq]
          _ = 0 := by ring1
      exact ExplicitField.mul_ne_zero hTwo (ExplicitField.mul_ne_zero op.ratio_ne_zero hη1Ne) h2
    -- Now pencilDiff takes the tangent branch! Match tanLam = op.lam and tanRatio = op.ratio!
    have hDqNe : D.mat.qform P₁.coords ≠ 0 := by
      intro h0; have h := s.eta_sq; rw [PonceletFlag.tangentDisc, h0, mul_zero, neg_zero] at h
      exact ExplicitField.square_nonzero_of_nonzero hη1Ne h
    have hLamEq : tanLam C D P₁.coords = op.lam := by
      -- Since Dlam.adj.qform (C.mat P₁) = 0, use the exact identity:
      -- (λ A + B).adj.qform (A P₁) = B.adj.qform (A P₁) - λ * A.det * B.qform P₁ when A.qform P₁ = 0!
      have hDlamTan : Dlam.adj.qform (C.mat.mulVec P₁.coords) = 0 := by
        have h0 := hProps.2.1
        change Dlam.adj.qform ℓ.coords = 0 at h0
        rw [hℓEq, Sym3.qform_scale] at h0
        exact ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.square_nonzero_of_nonzero hk) h0
      have hLinear : Dlam.adj.qform (C.mat.mulVec P₁.coords) =
          D.mat.adj.qform (C.mat.mulVec P₁.coords) -
            op.lam * (C.mat.det * D.mat.qform P₁.coords) := by
        -- Prove via 2-point frame!
        rcases exists_distinct_point_on_conic hTwo C P₁ s.onOuter with ⟨Q₂, hQ₂On, hQNe⟩
        rcases frame2_exists hTwo C s.onOuter hQ₂On hQNe with ⟨M, β, _, hMDet, hβ, _, hCong, hM0, _⟩
        set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
        have hβInv : β⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hβ
        have hββInv : β * β⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hβ
        have hMTℓ : M.transpose.mulVec (C.mat.mulVec P₁.coords) = Vec3.scale β ⟨0, 0, 1⟩ := by
          have h := Sym3.congruence_mulVec M C.mat ⟨1, 0, 0⟩; rw [hM0, hCong] at h
          have hStd : (Sym3.scale β (stdJPos K)).mulVec ⟨1, 0, 0⟩ = Vec3.scale β ⟨0, 0, 1⟩ := by
            unfold Sym3.scale stdJPos Sym3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
          rw [← h, hStd]
        have hMadjT : M.adj.transpose.mulVec ⟨0, 0, 1⟩ = Vec3.scale (β⁻¹ * M.det) (C.mat.mulVec P₁.coords) := by
          have h1 := congrArg M.adj.transpose.mulVec hMTℓ
          rw [← Mat3.mulVec_mul, Mat3.adj_transpose_mul_transpose, Mat3.mulVec_scale_one, Mat3.mulVec_scale] at h1
          have h2 := congrArg (Vec3.scale β⁻¹) h1
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm β⁻¹ β, hββInv, scale_one] at h2
          exact h2.symm
        have hEvalAdj : ∀ S : Sym3 K,
            (Sym3.scale β⁻¹ (Sym3.congruence M S)).adj.qform ⟨0, 0, 1⟩ =
              β⁻¹ ^ 4 * M.det ^ 2 * S.adj.qform (C.mat.mulVec P₁.coords) := by
          intro S
          have hScAdj : (Sym3.scale β⁻¹ (Sym3.congruence M S)).adj =
              Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose S.adj) := by
            have h1 : ∀ (k : K) (T : Sym3 K), (Sym3.scale k T).adj = Sym3.scale (k ^ 2) T.adj := by
              intro k T; unfold Sym3.scale Sym3.adj
              exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
            rw [h1, Sym3.adj_congruence]
          rw [hScAdj]
          have hQ : (Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose S.adj)).qform ⟨0, 0, 1⟩ =
              β⁻¹ ^ 2 * (Sym3.congruence M.adj.transpose S.adj).qform ⟨0, 0, 1⟩ := by
            unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [hQ, Sym3.qform_congruence, hMadjT, Sym3.qform_scale]; ring1
        have hFacNe : β⁻¹ ^ 4 * M.det ^ 2 ≠ 0 :=
          ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hβInv 4)
            (ExplicitField.square_nonzero_of_nonzero hMDet)
        apply ExplicitField.eq_of_mul_eq_mul_left hFacNe
        rw [← hEvalAdj Dlam]
        have hD'Eq : Sym3.scale β⁻¹ (Sym3.congruence M Dlam) = Sym3.pencil op.lam (stdJPos K) B' := by
          have hCongPen : Sym3.congruence M Dlam =
              Sym3.pencil op.lam (Sym3.congruence M C.mat) (Sym3.congruence M D.mat) := by
            unfold Dlam OrientedPencilConic.conic Sym3.congruence Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot
            exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
          rw [hCongPen, hCong]
          dsimp only [B']; unfold Sym3.pencil Sym3.scale
          have hScEntry : ∀ x y : K, β⁻¹ * (op.lam * (β * x) + y) = op.lam * x + β⁻¹ * y := fun x y => by
            calc β⁻¹ * (op.lam * (β * x) + y) = (β * β⁻¹) * op.lam * x + β⁻¹ * y := by ring1
              _ = op.lam * x + β⁻¹ * y := by rw [hββInv]; ring1
          exact Sym3.ext (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
            (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
        rw [hD'Eq]
        have hLHS : (Sym3.pencil op.lam (stdJPos K) B').adj.qform ⟨0, 0, 1⟩ =
            B'.adj.qform ⟨0, 0, 1⟩ - 2 * op.lam * B'.a00 := by
          unfold Sym3.pencil stdJPos Sym3.adj Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
        have hB'00 : B'.a00 = β⁻¹ * D.mat.qform P₁.coords := by
          have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [← hQ]; dsimp only [B']
          have hSc : (Sym3.scale β⁻¹ (Sym3.congruence M D.mat)).qform ⟨1, 0, 0⟩ =
              β⁻¹ * (Sym3.congruence M D.mat).qform ⟨1, 0, 0⟩ := by
            unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [hSc, Sym3.qform_congruence, hM0]
        have hADet : M.det ^ 2 * C.mat.det = 2 * β ^ 3 := by
          have h := Sym3.det_congruence M C.mat; rw [hCong] at h
          have hStd : (Sym3.scale β (stdJPos K)).det = 2 * β ^ 3 := by
            unfold Sym3.scale stdJPos Sym3.det; ring1
          rw [hStd] at h; exact h.symm
        rw [hLHS, hEvalAdj D.mat, hB'00]
        calc β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              2 * op.lam * (β⁻¹ * D.mat.qform P₁.coords)
            = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              (β * β⁻¹) ^ 3 * (2 * op.lam * (β⁻¹ * D.mat.qform P₁.coords)) := by rw [hββInv]; ring1
          _ = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              op.lam * β⁻¹ ^ 4 * (2 * β ^ 3) * D.mat.qform P₁.coords := by ring1
          _ = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              op.lam * β⁻¹ ^ 4 * (M.det ^ 2 * C.mat.det) * D.mat.qform P₁.coords := by rw [← hADet]
          _ = _ := by ring1
      unfold tanLam
      have hDen := ExplicitField.mul_ne_zero C.det_ne_zero hDqNe
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      rw [ExplicitField.div_mul_cancel _ hDen]
      calc D.mat.adj.qform (C.mat.mulVec P₁.coords)
          = (D.mat.adj.qform (C.mat.mulVec P₁.coords) - op.lam * (C.mat.det * D.mat.qform P₁.coords)) +
              op.lam * (C.mat.det * D.mat.qform P₁.coords) := by ring1
        _ = 0 + op.lam * (C.mat.det * D.mat.qform P₁.coords) := by rw [← hLinear, hDlamTan]
        _ = _ := by ring1
    have hRatEq : tanRatio C D P₁.coords s.eta = op.ratio := by
      unfold tanRatio; rw [hLamEq]
      have hCrAP : Vec3.cross P₁.coords (Dlam.adj.mulVec (C.mat.mulVec P₁.coords)) =
          Vec3.scale μ₁ (C.mat.mulVec P₁.coords) := by
        rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr1
        have h := congrArg (Vec3.scale k⁻¹) hCr1
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
          ExplicitField.mul_inv_cancel _ hk, scale_one] at h
        rw [h]; congr 1
        calc k⁻¹ * (μ₁ * k) = μ₁ * (k * k⁻¹) := by ring1
          _ = μ₁ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
          _ = μ₁ := by ring1
      have hAPNe : C.mat.mulVec P₁.coords ≠ Vec3.zero := Sym3.mulVec_ne_zero C.det_ne_zero P₁.nonzero
      change vecRatio (Vec3.cross P₁.coords (Dlam.adj.mulVec (C.mat.mulVec P₁.coords)))
        (C.mat.mulVec P₁.coords) / s.eta = op.ratio
      rw [vecRatio_of_scale hAPNe hCrAP]
      apply ExplicitField.eq_of_mul_eq_mul_right hη1Ne
      rw [ExplicitField.div_mul_cancel _ hη1Ne]
    unfold pencilDiff OrientedPencilConic.toPoint
    rw [dite_eq_right (fun h => hNotEq ((PencilState.beq_eq_true_iff _ _).mp h)),
      dite_eq_left ((P2Point.beq_eq_true_iff _ _).mpr hPt)]
    apply Point.affine_ext
    · rw [hLamEq]; unfold OrientedPencilConic.lam
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
    · rw [hRatEq]; unfold OrientedPencilConic.ratio
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
  · -- Secant chord case: ¬ P₁.Eq P₂!
    have hPt : ¬ P₁.Eq P₂ := fun h => hbPt ((P2Point.beq_eq_true_iff _ _).mpr h)
    have hNotEq : ¬ s.Eq s' := fun ⟨c, hc, hP, _⟩ => hPt ⟨c, hc, hP⟩
    have hCrNe : Vec3.cross P₁.coords P₂.coords ≠ Vec3.zero := fun hZ =>
      hPt ((projEq_iff_cross_eq_zero P₁.nonzero P₂.nonzero).mpr hZ)
    -- Since both P₁ and P₂ lie on ℓ, ℓ = k • (P₁ × P₂) with k ≠ 0:
    rcases projEq_cross_of_dot_zero hCrNe ℓ.nonzero hProps.1 hP₂Inc with ⟨k, hk, hℓEq⟩
    have hCr1' : Vec3.cross P₁.coords (Dlam.adj.mulVec (Vec3.cross P₁.coords P₂.coords)) =
        Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords) := by
      rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr1
      have h := congrArg (Vec3.scale k⁻¹) hCr1
      rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
        ExplicitField.mul_inv_cancel _ hk, scale_one] at h
      rw [h]; congr 1
      calc k⁻¹ * (μ₁ * k) = μ₁ * (k * k⁻¹) := by ring1
        _ = μ₁ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
        _ = μ₁ := by ring1
    have hCr2' : Vec3.cross P₂.coords (Dlam.adj.mulVec (Vec3.cross P₁.coords P₂.coords)) =
        Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords) := by
      rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr2
      have h := congrArg (Vec3.scale k⁻¹) hCr2
      rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
        ExplicitField.mul_inv_cancel _ hk, scale_one] at h
      rw [h]; congr 1
      calc k⁻¹ * (μ₂ * k) = μ₂ * (k * k⁻¹) := by ring1
        _ = μ₂ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
        _ = μ₂ := by ring1
    -- Vector BAC-CAB equations (1) and (2):
    have hEq1 : Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
        (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords)) =
        Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords) := by
      have hBac : Vec3.cross P₁.coords (Vec3.cross (Dlam.mulVec P₁.coords) (Dlam.mulVec P₂.coords)) =
          Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords)) := by
        unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [← hBac, Sym3.cross_mulVec]; exact hCr1'
    have hEq2 : Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
        (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords)) =
        Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords) := by
      have hBac : Vec3.cross P₂.coords (Vec3.cross (Dlam.mulVec P₁.coords) (Dlam.mulVec P₂.coords)) =
          Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords)) := by
        unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [← hBac, Sym3.cross_mulVec]; exact hCr2'
    -- Cross P₂ with Dlam.adj (hEq1) ⇒ -(Dlam.det * Dlam.bform P₁ P₂) = μ₁ * μ₂!
    have hBformProd : -(Dlam.det * Dlam.bform P₁.coords P₂.coords) = μ₁ * μ₂ := by
      have hStep := congrArg (fun v => Vec3.cross P₂.coords (Dlam.adj.mulVec v)) hEq1
      rw [Sym3.mulVec_sub, Sym3.mulVec_scale, Sym3.mulVec_scale, Sym3.adj_mulVec_mulVec,
        Sym3.adj_mulVec_mulVec, Sym3.mulVec_scale, cross_scale_right, hCr2'] at hStep
      have hLHS : Vec3.cross P₂.coords (Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords)
          (Vec3.scale Dlam.det P₁.coords)) (Vec3.scale (Dlam.qform P₁.coords) (Vec3.scale Dlam.det P₂.coords))) =
          Vec3.scale (-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) (Vec3.cross P₁.coords P₂.coords) := by
        unfold Vec3.cross Vec3.sub Vec3.scale
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hStep' := hLHS.symm.trans (hStep.trans (Vec3.scale_scale μ₁ μ₂ (Vec3.cross P₁.coords P₂.coords)))
      exact eq_of_scale_eq hCrNe hStep'
    -- Extract chordLam = op.lam:
    have hDlamDet : Dlam.det = D.mat.det * op.ratio ^ 2 := op.det_eq
    have hLamEq : chordLam C D P₁.coords s.eta P₂.coords s'.eta = op.lam := by
      have hBfC := bform_ne_zero_of_ne C s.onOuter s'.onOuter hPt
      have hR2 := ExplicitField.square_nonzero_of_nonzero op.ratio_ne_zero
      have hDetBform : D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords +
          D.mat.bform P₁.coords P₂.coords) = s.eta * s'.eta := by
        apply ExplicitField.eq_of_mul_eq_mul_left hR2
        have hLin : Dlam.bform P₁.coords P₂.coords =
            op.lam * C.mat.bform P₁.coords P₂.coords + D.mat.bform P₁.coords P₂.coords := by
          unfold Dlam OrientedPencilConic.conic Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot; ring1
        calc op.ratio ^ 2 * (D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords +
              D.mat.bform P₁.coords P₂.coords))
            = -(-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) := by rw [← hLin, hDlamDet]; ring1
          _ = -(μ₁ * μ₂) := by rw [hBformProd]
          _ = op.ratio ^ 2 * (s.eta * s'.eta) := by dsimp only [μ₁]; rw [hμ₂Eq]; ring1
      unfold chordLam
      apply ExplicitField.eq_of_mul_eq_mul_right hBfC
      rw [ExplicitField.div_mul_cancel _ hBfC]
      apply ExplicitField.eq_of_mul_eq_mul_left D.det_ne_zero
      calc D.mat.det * (s.eta * s'.eta / D.mat.det - D.mat.bform P₁.coords P₂.coords)
          = s.eta * s'.eta / D.mat.det * D.mat.det - D.mat.det * D.mat.bform P₁.coords P₂.coords := by ring1
        _ = s.eta * s'.eta - D.mat.det * D.mat.bform P₁.coords P₂.coords := by
              rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
        _ = D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords + D.mat.bform P₁.coords P₂.coords) -
              D.mat.det * D.mat.bform P₁.coords P₂.coords := by rw [← hDetBform]
        _ = D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords) := by ring1
    -- Extract chordRatio = op.ratio:
    have hμ1Sq : Dlam.det * Dlam.qform P₁.coords = -(μ₁ ^ 2) := by
      have h : μ₁ ^ 2 = -(Dlam.det * Dlam.qform P₁.coords) := hSq1
      calc Dlam.det * Dlam.qform P₁.coords = -(-(Dlam.det * Dlam.qform P₁.coords)) := by ring1
        _ = -(μ₁ ^ 2) := by rw [← h]
    have hμ2Sq : Dlam.det * Dlam.qform P₂.coords = -(μ₂ ^ 2) := by
      have h : μ₂ ^ 2 = -(Dlam.det * Dlam.qform P₂.coords) :=
        (cross_adj_mulVec_prop Dlam P₂.coords ℓ.coords P₂.nonzero ℓ.nonzero hP₂Inc hProps.2.1).2
      calc Dlam.det * Dlam.qform P₂.coords = -(-(Dlam.det * Dlam.qform P₂.coords)) := by ring1
        _ = -(μ₂ ^ 2) := by rw [← h]
    have hVecEq : Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
        (Vec3.scale μ₁ (Dlam.mulVec P₂.coords)) =
        Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords) := by
      have hM1 : Vec3.scale μ₁ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
          (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale μ₁ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
        have h := congrArg (Vec3.scale Dlam.det) hEq1
        have hLHS : Vec3.scale Dlam.det (Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords))) =
            Vec3.scale μ₁ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
              (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) := by
          have hbf : Dlam.det * Dlam.bform P₁.coords P₂.coords = -(μ₁ * μ₂) := by rw [← hBformProd]; ring1
          unfold Vec3.scale Vec3.sub Vec3.add
          exact Vec3.ext
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).t -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).t)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).t -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).t := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).t - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).t := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).r -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).r)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).r -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).r := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).r - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).r := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).s -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).s)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).s -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).s := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).s - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).s := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
        have hRHS : Vec3.scale Dlam.det (Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords)) =
            Vec3.scale μ₁ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm Dlam.det μ₁]
        exact hLHS.symm.trans (h.trans hRHS)
      have hM2 : Vec3.scale μ₂ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
          (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale μ₂ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
        have h := congrArg (Vec3.scale Dlam.det) hEq2
        have hLHS : Vec3.scale Dlam.det (Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords))) =
            Vec3.scale μ₂ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
              (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) := by
          have hbf : Dlam.det * Dlam.bform P₁.coords P₂.coords = -(μ₁ * μ₂) := by rw [← hBformProd]; ring1
          unfold Vec3.scale Vec3.sub Vec3.add
          exact Vec3.ext
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).t -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).t)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).t -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).t := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).t - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).t := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).r -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).r)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).r -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).r := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).r - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).r := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).s -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).s)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).s -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).s := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).s - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).s := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
        have hRHS : Vec3.scale Dlam.det (Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords)) =
            Vec3.scale μ₂ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm Dlam.det μ₂]
        exact hLHS.symm.trans (h.trans hRHS)
      by_cases h1 : μ₁ ≠ 0
      · have h := congrArg (Vec3.scale μ₁⁻¹) hM1
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm μ₁⁻¹ μ₁,
          ExplicitField.mul_inv_cancel _ h1, scale_one, scale_one] at h
        exact h
      · have hμ1Z : μ₁ = 0 := by by_cases h : μ₁ = 0; exact h; exact False.elim (h1 h)
        by_cases h2 : μ₂ ≠ 0
        · have h := congrArg (Vec3.scale μ₂⁻¹) hM2
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm μ₂⁻¹ μ₂,
            ExplicitField.mul_inv_cancel _ h2, scale_one, scale_one] at h
          exact h
        · exfalso
          have hμ2Z : μ₂ = 0 := by by_cases h : μ₂ = 0; exact h; exact False.elim (h2 h)
          have hOn1 : op.conic.contains P₁ := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            rw [hμ1Sq, hμ1Z]; ring1
          have hOn2 : op.conic.contains P₂ := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            rw [hμ2Sq, hμ2Z]; ring1
          have hBf0 : Dlam.bform P₁.coords P₂.coords = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            calc Dlam.det * Dlam.bform P₁.coords P₂.coords
                = -(-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) := by ring1
              _ = -(μ₁ * μ₂) := by rw [hBformProd]
              _ = -(0 * 0) := by rw [hμ1Z, hμ2Z]
              _ = 0 := by ring1
          exact bform_ne_zero_of_ne op.conic hOn1 hOn2 hPt hBf0
    have hRhsEq : chordRhs C D P₁.coords s.eta P₂.coords s'.eta =
        Vec3.scale op.ratio (Vec3.cross P₁.coords P₂.coords) := by
      unfold chordRhs; rw [hLamEq]
      have hSc := congrArg (Vec3.scale (D.mat.det * op.ratio)⁻¹) hVecEq
      have hDen := ExplicitField.mul_ne_zero D.det_ne_zero op.ratio_ne_zero
      have hInv := ExplicitField.mul_inv_cancel _ hDen
      have hInvD : D.mat.det⁻¹ * D.mat.det = 1 := by
        rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ D.det_ne_zero
      have hInvR : op.ratio⁻¹ * op.ratio = 1 := by
        rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ op.ratio_ne_zero
      have hLHS : Vec3.scale (D.mat.det * op.ratio)⁻¹
          (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
            (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale D.mat.det⁻¹ (Vec3.add (Vec3.scale s'.eta (Dlam.mulVec P₁.coords))
            (Vec3.scale s.eta (Dlam.mulVec P₂.coords))) := by
        have hCoeff : (D.mat.det * op.ratio)⁻¹ * op.ratio = D.mat.det⁻¹ := by
          apply ExplicitField.eq_of_mul_eq_mul_right D.det_ne_zero
          rw [hInvD]; calc (D.mat.det * op.ratio)⁻¹ * op.ratio * D.mat.det
              = (D.mat.det * op.ratio) * (D.mat.det * op.ratio)⁻¹ := by ring1
            _ = 1 := hInv
        dsimp only [μ₁]; rw [hμ₂Eq]
        unfold Vec3.scale Vec3.add
        exact Vec3.ext
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).t +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).t)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).t + s.eta * (Dlam.mulVec P₂.coords).t) := by ring1
              _ = _ := by rw [hCoeff])
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).r +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).r)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).r + s.eta * (Dlam.mulVec P₂.coords).r) := by ring1
              _ = _ := by rw [hCoeff])
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).s +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).s)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).s + s.eta * (Dlam.mulVec P₂.coords).s) := by ring1
              _ = _ := by rw [hCoeff])
      have hRHS : Vec3.scale (D.mat.det * op.ratio)⁻¹
          (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) =
          Vec3.scale op.ratio (Vec3.cross P₁.coords P₂.coords) := by
        rw [Vec3.scale_scale]
        congr 1; rw [hDlamDet]
        calc (D.mat.det * op.ratio)⁻¹ * (D.mat.det * op.ratio ^ 2)
            = ((D.mat.det * op.ratio) * (D.mat.det * op.ratio)⁻¹) * op.ratio := by ring1
          _ = 1 * op.ratio := by rw [hInv]
          _ = op.ratio := by ring1
      rw [hLHS, hRHS] at hSc; exact hSc
    have hRatEq : chordRatio C D P₁.coords s.eta P₂.coords s'.eta = op.ratio :=
      vecRatio_of_scale hCrNe hRhsEq
    unfold pencilDiff OrientedPencilConic.toPoint
    rw [dite_eq_right (fun h => hNotEq ((PencilState.beq_eq_true_iff _ _).mp h)),
      dite_eq_right (fun h => hPt ((P2Point.beq_eq_true_iff _ _).mp h))]
    apply Point.affine_ext
    · rw [hLamEq]; unfold OrientedPencilConic.lam
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
    · rw [hRatEq]; unfold OrientedPencilConic.ratio
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]

/-- `pencilStep` respects projective state equivalence `PencilState.Eq`. -/
theorem pencilStep_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) {s₁ s₂ : PencilState C D} (h : s₁.Eq s₂) :
    (pencilStep hTwo op s₁).Eq (pencilStep hTwo op s₂) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  calc pencilDiff hTwo C D hSm (pencilStep hTwo op s₁) (pencilStep hTwo op s₂)
      = Point.add (pencilDiff hTwo C D hSm (pencilStep hTwo op s₁) s₁)
          (pencilDiff hTwo C D hSm s₁ (pencilStep hTwo op s₂)) :=
            (pencilDiff_add hTwo C D hSm _ s₁ _).symm
    _ = Point.add (pencilDiff hTwo C D hSm s₁ (pencilStep hTwo op s₁)).neg
          (Point.add (pencilDiff hTwo C D hSm s₁ s₂)
            (pencilDiff hTwo C D hSm s₂ (pencilStep hTwo op s₂))) := by
          rw [pencilDiff_antisymm hTwo C D hSm s₁ (pencilStep hTwo op s₁),
            ← pencilDiff_add hTwo C D hSm s₁ s₂ (pencilStep hTwo op s₂)]
    _ = Point.add op.toPoint.neg (Point.add .zero op.toPoint) := by
          rw [pencilDiff_pencilStep, pencilDiff_pencilStep,
            (pencilDiff_eq_zero_iff hTwo C D hSm s₁ s₂).mpr h]
    _ = .zero := by rw [Point.zero_add, Point.add_comm, Point.add_neg_cancel]

/-- **Poncelet Commutativity Theorem**: for any two oriented smooth conics `op₁, op₂` in the
same smooth pencil `(C, D)`, their Poncelet steps commute on `PencilState C D`:
`T_{P₂}(T_{P₁}(s)) ≃ T_{P₁}(T_{P₂}(s))`. -/
theorem pencilStep_comm [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op₁ op₂ : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)).Eq
      (pencilStep hTwo op₁ (pencilStep hTwo op₂ s)) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  have h12 : pencilDiff hTwo C D hSm s (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)) =
      Point.add op₁.toPoint op₂.toPoint := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op₁ s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
  have h21 : pencilDiff hTwo C D hSm s (pencilStep hTwo op₁ (pencilStep hTwo op₂ s)) =
      Point.add op₂.toPoint op₁.toPoint := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op₂ s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
  calc pencilDiff hTwo C D hSm (pencilStep hTwo op₂ (pencilStep hTwo op₁ s))
          (pencilStep hTwo op₁ (pencilStep hTwo op₂ s))
      = Point.add (pencilDiff hTwo C D hSm (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)) s)
          (pencilDiff hTwo C D hSm s (pencilStep hTwo op₁ (pencilStep hTwo op₂ s))) :=
            (pencilDiff_add hTwo C D hSm _ s _).symm
    _ = Point.add (Point.add op₁.toPoint op₂.toPoint).neg (Point.add op₂.toPoint op₁.toPoint) := by
          rw [pencilDiff_antisymm hTwo C D hSm, h12, h21]
    _ = .zero := by rw [Point.add_comm op₂.toPoint op₁.toPoint, Point.add_comm, Point.add_neg_cancel]

/-- Reversed-orientation cancellation: `T_{-P}(T_P(s)) ≃ s`. -/
theorem pencilStep_neg_cancel [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilStep hTwo op.neg (pencilStep hTwo op s)).Eq s := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  have hSum : pencilDiff hTwo C D hSm s (pencilStep hTwo op.neg (pencilStep hTwo op s)) = .zero := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
    exact Point.add_neg_cancel op.toPoint
  rw [pencilDiff_antisymm hTwo C D hSm, hSum]; rfl

/-- Variable mixed-conic Poncelet walk along a finite list `steps` of oriented pencil conics:
applies each `pencilStep hTwo op` in order. -/
@[expose] def pencilWalk [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    List (OrientedPencilConic C D hSm) → PencilState C D → PencilState C D
  | [], s => s
  | op :: ops, s => pencilWalk hTwo ops (pencilStep hTwo op s)

/-- Total elliptic-curve translation sum `∑ P_{λ_i}` of a list of oriented pencil conics. -/
@[expose] def pencilStepSum [DecidableEq K]
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    List (OrientedPencilConic C D hSm) → Point (pencilCurve C D hSm)
  | [] => .zero
  | op :: ops => Point.add op.toPoint (pencilStepSum ops)

/-- Total elliptic displacement of a mixed Poncelet walk equals `pencilStepSum steps`. -/
theorem pencilDiff_pencilWalk [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D),
      pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s) = pencilStepSum steps
  | [], s => (pencilDiff_eq_zero_iff hTwo C D hSm s s).mpr (PencilState.Eq.refl s)
  | op :: ops, s => by
      dsimp only [pencilWalk, pencilStepSum]
      rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op s),
        pencilDiff_pencilStep, pencilDiff_pencilWalk hTwo ops]

/-- **Poncelet's General Pencil Closure Theorem**: a variable mixed `m`-gon inscribed in `C`
whose `i`-th side is tangent to the oriented pencil conic `steps[i]` closes from `s` if and only
if the elliptic-curve sum `∑ P_{λ_i} = 𝒪` on `pencilCurve C D hSm`. -/
theorem poncelet_general_pencil_closure [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo steps s).Eq s ↔ pencilStepSum steps = .zero := by
  constructor
  · intro h
    rw [← pencilDiff_pencilWalk hTwo steps s]
    exact (pencilDiff_eq_zero_iff hTwo C D hSm s _).mpr h.symm
  · intro h
    have h0 : pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s) = .zero := by
      rw [pencilDiff_pencilWalk]; exact h
    exact ((pencilDiff_eq_zero_iff hTwo C D hSm s _).mp h0).symm

/-- **Poncelet's General Pencil Porism**: mixed-conic closure is completely independent of the
starting oriented state `s₁, s₂` on `C`. -/
theorem poncelet_general_pencil_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s₁ s₂ : PencilState C D) :
    (pencilWalk hTwo steps s₁).Eq s₁ ↔ (pencilWalk hTwo steps s₂).Eq s₂ :=
  Iff.trans (poncelet_general_pencil_closure hTwo steps s₁)
    (poncelet_general_pencil_closure hTwo steps s₂).symm

/-- `pencilWalk` respects projective state equivalence `PencilState.Eq`. -/
theorem pencilWalk_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)) {s₁ s₂ : PencilState C D},
      s₁.Eq s₂ → (pencilWalk hTwo steps s₁).Eq (pencilWalk hTwo steps s₂)
  | [], _, _, h => h
  | op :: ops, _, _, h => pencilWalk_congr hTwo ops (pencilStep_congr hTwo op h)

/-- Composition law for mixed Poncelet walks: `pencilWalk (l₁ ++ l₂) s = pencilWalk l₂ (pencilWalk l₁ s)`. -/
theorem pencilWalk_append [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (l₁ l₂ : List (OrientedPencilConic C D hSm)) (s : PencilState C D),
      pencilWalk hTwo (l₁ ++ l₂) s = pencilWalk hTwo l₂ (pencilWalk hTwo l₁ s)
  | [], _, _ => rfl
  | op :: ops, l₂, s => pencilWalk_append hTwo ops l₂ (pencilStep hTwo op s)

/-- Additivity of `pencilStepSum` over list concatenation. -/
theorem pencilStepSum_append [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (l₁ l₂ : List (OrientedPencilConic C D hSm)),
      pencilStepSum (l₁ ++ l₂) = Point.add (pencilStepSum l₁) (pencilStepSum l₂)
  | [], l₂ => (Point.zero_add _).symm
  | op :: ops, l₂ => by
      dsimp only [List.cons_append, pencilStepSum]
      rw [pencilStepSum_append hTwo ops l₂, Point.add_assoc hTwo]

/-- **Generalized Poncelet Commutativity inside arbitrary walks**: swapping any two adjacent
conics in a mixed Poncelet walk produces a projectively identical terminal state. -/
theorem pencilWalk_swap [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (pre post : List (OrientedPencilConic C D hSm))
    (op₁ op₂ : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilWalk hTwo (pre ++ op₁ :: op₂ :: post) s).Eq
      (pencilWalk hTwo (pre ++ op₂ :: op₁ :: post) s) := by
  rw [pencilWalk_append, pencilWalk_append]
  dsimp only [pencilWalk]
  exact pencilWalk_congr hTwo post (pencilStep_comm hTwo op₁ op₂ (pencilWalk hTwo pre s))

/-- `pencilStepSum` is invariant under list reversal. -/
theorem pencilStepSum_reverse [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)),
      pencilStepSum steps.reverse = pencilStepSum steps
  | [] => rfl
  | op :: ops => by
      rw [reverse_cons, pencilStepSum_append hTwo ops.reverse [op],
        pencilStepSum_reverse hTwo ops]
      dsimp only [pencilStepSum]
      rw [Point.add_zero, Point.add_comm]

/-- **Order-Reversal Invariance of Mixed Poncelet Walks**: reversing the order of the tangent
pencil conics yields the exact same terminal state `pencilWalk steps.reverse s ≃ pencilWalk steps s`. -/
theorem pencilWalk_reverse [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo steps.reverse s).Eq (pencilWalk hTwo steps s) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  calc pencilDiff hTwo C D hSm (pencilWalk hTwo steps.reverse s) (pencilWalk hTwo steps s)
      = Point.add (pencilDiff hTwo C D hSm (pencilWalk hTwo steps.reverse s) s)
          (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s)) :=
            (pencilDiff_add hTwo C D hSm _ s _).symm
    _ = Point.add (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps.reverse s)).neg
          (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s)) := by
            rw [pencilDiff_antisymm hTwo C D hSm]
    _ = Point.add (pencilStepSum steps.reverse).neg (pencilStepSum steps) := by
            rw [pencilDiff_pencilWalk, pencilDiff_pencilWalk]
    _ = Point.add (pencilStepSum steps).neg (pencilStepSum steps) := by
            rw [pencilStepSum_reverse hTwo steps]
    _ = .zero := Point.neg_add_cancel _

/-- **Cyclic-Rotation Invariance of Mixed Poncelet Closure**: a mixed walk `(l₁ ++ l₂)` closes
iff its cyclic shift `(l₂ ++ l₁)` closes. -/
theorem pencilWalk_rotate_closure_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (l₁ l₂ : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo (l₁ ++ l₂) s).Eq s ↔ (pencilWalk hTwo (l₂ ++ l₁) s).Eq s := by
  refine Iff.trans (poncelet_general_pencil_closure hTwo (l₁ ++ l₂) s) ?_
  refine Iff.trans ?_ (poncelet_general_pencil_closure hTwo (l₂ ++ l₁) s).symm
  rw [pencilStepSum_append hTwo l₁ l₂, pencilStepSum_append hTwo l₂ l₁, Point.add_comm]

/-- Repeating the base conic `D` `n` times has total elliptic displacement `n • pencilPoint C D`. -/
theorem pencilStepSum_replicate_base [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ∀ n : Nat,
      pencilStepSum (List.replicate n (OrientedPencilConic.base C D hSm)) =
        Point.nsmul n (pencilPoint C D hSm)
  | 0 => rfl
  | n + 1 => by
      dsimp only [List.replicate, pencilStepSum]
      rw [pencilStepSum_replicate_base hTwo C D hSm n]
      change Point.add (pencilPoint C D hSm) (Point.nsmul n (pencilPoint C D hSm)) =
        Point.add (Point.nsmul n (pencilPoint C D hSm)) (pencilPoint C D hSm)
      exact Point.add_comm _ _

/-- **Unification of General Pencil Closure with Classical Single-Conic Poncelet Closure**:
repeating the base inner conic `D` `n` times in `pencilWalk` closes iff `n • P₀ = 𝒪` on `E_pencil`. -/
theorem poncelet_general_pencil_replicate_base [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) (n : Nat) (s : PencilState C D) :
    (pencilWalk hTwo (List.replicate n (OrientedPencilConic.base C D hSm)) s).Eq s ↔
      Point.nsmul n (pencilPoint C D hSm) = .zero := by
  refine Iff.trans (poncelet_general_pencil_closure hTwo _ s) ?_
  rw [pencilStepSum_replicate_base hTwo C D hSm n]

end

end Purelib.Geometry.Poncelet
