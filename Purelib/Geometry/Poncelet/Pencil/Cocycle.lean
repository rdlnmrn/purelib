module

public import Purelib.Geometry.Poncelet.Pencil.Frames
import Purelib.Algebra.Group.Negation
import Purelib.Curves.Elliptic.Associativity
import Purelib.Tactic.Ring

/-!
# Intrinsic pencil difference map and exact cocycle theorem

Proves congruence and scaling invariance of coordinate-free pencil difference
formulas and establishes the exact cocycle identity for `pencilDiff`.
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


/-! ## Coordinate-free `pencilDiff` formulas and congruence/scaling invariance -/

/-- Chord pencil parameter `λ` between two distinct states `(P₁, η₁)` and `(P₂, η₂)`. -/
@[expose] def chordLam (C D : SmoothConic K) (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : K :=
  (η₁ * η₂ / D.mat.det - D.mat.bform P₁ P₂) / C.mat.bform P₁ P₂

/-- Chord orientation numerator vector `det(B)⁻¹ • (η₂ (D_λ P₁) + η₁ (D_λ P₂))`. -/
@[expose] def chordRhs (C D : SmoothConic K) (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : Vec3 K :=
  let Dlam := Sym3.pencil (chordLam C D P₁ η₁ P₂ η₂) C.mat D.mat
  Vec3.scale D.mat.det⁻¹ (Vec3.add (Vec3.scale η₂ (Dlam.mulVec P₁)) (Vec3.scale η₁ (Dlam.mulVec P₂)))

/-- Chord orientation ratio `r = vecRatio (chordRhs ...) (P₁ × P₂)`. -/
@[expose] def chordRatio [DecidableEq K] (C D : SmoothConic K)
    (P₁ : Vec3 K) (η₁ : K) (P₂ : Vec3 K) (η₂ : K) : K :=
  vecRatio (chordRhs C D P₁ η₁ P₂ η₂) (Vec3.cross P₁ P₂)

/-- Tangent pencil parameter `λ_tan = (A P)ᵀ B.adj (A P) / (det(A) · Pᵀ B P)`. -/
@[expose] def tanLam (C D : SmoothConic K) (P : Vec3 K) : K :=
  D.mat.adj.qform (C.mat.mulVec P) / (C.mat.det * D.mat.qform P)

/-- Tangent orientation ratio `r_tan = vecRatio (P × (D_tan.adj (A P))) (A P) / η`. -/
@[expose] def tanRatio [DecidableEq K] (C D : SmoothConic K) (P : Vec3 K) (η : K) : K :=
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
theorem pencilDiff_chord_props [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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
theorem pencilDiff_tan_props [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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
@[expose] def pencilDiff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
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


end

end Purelib.Geometry.Poncelet
